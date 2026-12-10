import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Compress.Interface
import LeanSwe.Io.Process.Interface
import LeanSweProofs.Io.Compress.Model
import LeanSweProofs.World
import Std.Data.HashMap.Basic

/-!
Differential fuzz suite and isolated mount-namespace runtime probes for `LeanSwe.Io.Compress`.
-/

namespace Fuzz.Compress

open Fuzz.Common
open LeanSwe.Io.Compress
open LeanSwe.Io.Process
open LeanSweProofs.Io.Compress.Model
open LeanSweProofs.World

private def allCodecs : Array Codec := #[.zstd, .xz, .gzip]

private def codecName : Codec → String
  | .zstd => "zstd"
  | .xz => "xz"
  | .gzip => "gzip"

private def codecTag : Codec → UInt8
  | .zstd => 0
  | .xz => 1
  | .gzip => 2

private def unboundedCapTag : UInt64 := UInt64.ofNat (UInt64.size - 1)

private def capKey : Option Nat → UInt64
  | none => unboundedCapTag
  | some c => UInt64.ofNat (min c (UInt64.size - 2))

private def repByte (n : Nat) (b : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate n b)

private def concatBytes (parts : Array ByteArray) : ByteArray :=
  parts.foldl (init := ByteArray.empty) (· ++ ·)

private def pushU32BE (bs : ByteArray) (n : Nat) : ByteArray :=
  bs
    |>.push ((n >>> 24) &&& 0xFF).toUInt8
    |>.push ((n >>> 16) &&& 0xFF).toUInt8
    |>.push ((n >>> 8) &&& 0xFF).toUInt8
    |>.push (n &&& 0xFF).toUInt8

private def pushU64BE (bs : ByteArray) (v : UInt64) : ByteArray :=
  let hi := (v >>> 32).toNat
  let lo := (v &&& 0xFFFFFFFF).toNat
  pushU32BE (pushU32BE bs hi) lo

private def readU32BE (bs : ByteArray) (pos : Nat) : Option Nat :=
  if h : pos + 4 ≤ bs.size then
    some (
      (bs[pos].toNat <<< 24) |||
      (bs[pos + 1].toNat <<< 16) |||
      (bs[pos + 2].toNat <<< 8) |||
      bs[pos + 3].toNat
    )
  else
    none

private def flipBit (bs : ByteArray) (byteIdx bitIdx : Nat) : ByteArray :=
  if h : byteIdx < bs.size then
    let mask : UInt8 := (1 : UInt8) <<< (bitIdx % 8).toUInt8
    bs.set byteIdx (bs[byteIdx] ^^^ mask) h
  else
    bs

private def mkZstdSkippable (variant : UInt8) (payload : ByteArray) : ByteArray :=
  let n := payload.size
  let hdr := ByteArray.mk #[
    (0x50 + (variant % 16)), 0x2A, 0x4D, 0x18,
    (n &&& 0xFF).toUInt8,
    ((n >>> 8) &&& 0xFF).toUInt8,
    ((n >>> 16) &&& 0xFF).toUInt8,
    ((n >>> 24) &&& 0xFF).toUInt8
  ]
  hdr ++ payload

private def assertTrue (msg : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError msg)

private def runProgram (primary fallback : String) (args : Array String)
    (stdin : ByteArray) : IO RunResult := do
  let mkSpec (prog : String) : RunSpec := {
    program := prog.toUTF8
    args := args.map String.toUTF8
    env := some #[("LC_ALL".toUTF8, "C".toUTF8)]
    stdin
    maxOutputBytes := none
    timeoutMs := some 60000
  }
  let res ← match ← LeanSwe.Io.Process.run (mkSpec primary) with
    | .error .notFound => LeanSwe.Io.Process.run (mkSpec fallback)
    | other => pure other
  match res with
  | .ok r => pure r
  | .error e => throw (IO.userError s!"helper {primary} failed to execute: {repr e}")

private def runPython (script : String) (stdin : ByteArray) : IO ByteArray := do
  let r ← runProgram "/usr/bin/python3" "/bin/python3" #["-c", script] stdin
  match r.status with
  | .exited 0 => pure r.stdout
  | status =>
    let err := (String.fromUTF8? r.stderr).getD "(non-UTF-8 stderr)"
    throw (IO.userError s!"python3 oracle exited with {repr status}: {err}")

private def pyLoadZstd : String :=
  "import ctypes, ctypes.util\n" ++
  "def load_zstd():\n" ++
  "    for cand in (ctypes.util.find_library('zstd'), 'libzstd.so.1', '/usr/lib/x86_64-linux-gnu/libzstd.so.1'):\n" ++
  "        if not cand:\n" ++
  "            continue\n" ++
  "        try:\n" ++
  "            return ctypes.CDLL(cand)\n" ++
  "        except OSError:\n" ++
  "            pass\n" ++
  "    raise RuntimeError('libzstd.so.1 unavailable')\n"

private def pyDecodeScript : String :=
  pyLoadZstd ++
  "import lzma, struct, sys, zlib\n" ++
  "UNBOUNDED = (1 << 64) - 1\n" ++
  "MAX_ORACLE = 2 * 1024 * 1024\n" ++
  "ZSTD_MAX_WINDOW_DESC = 0x88\n" ++
  "ZSTD_MAX_WINDOW_BYTES = 1 << 27\n" ++
  "XZ_CHECKS = (0x00, 0x01, 0x04, 0x0A)\n" ++
  "class ZstdInBuffer(ctypes.Structure):\n" ++
  "    _fields_ = [('src', ctypes.c_void_p), ('size', ctypes.c_size_t), ('pos', ctypes.c_size_t)]\n" ++
  "class ZstdOutBuffer(ctypes.Structure):\n" ++
  "    _fields_ = [('dst', ctypes.c_void_p), ('size', ctypes.c_size_t), ('pos', ctypes.c_size_t)]\n" ++
  "ZSTD = load_zstd()\n" ++
  "ZSTD.ZSTD_createDStream.argtypes = []\n" ++
  "ZSTD.ZSTD_createDStream.restype = ctypes.c_void_p\n" ++
  "ZSTD.ZSTD_freeDStream.argtypes = [ctypes.c_void_p]\n" ++
  "ZSTD.ZSTD_freeDStream.restype = ctypes.c_size_t\n" ++
  "ZSTD.ZSTD_initDStream.argtypes = [ctypes.c_void_p]\n" ++
  "ZSTD.ZSTD_initDStream.restype = ctypes.c_size_t\n" ++
  "ZSTD.ZSTD_decompressStream.argtypes = [ctypes.c_void_p, ctypes.POINTER(ZstdOutBuffer), ctypes.POINTER(ZstdInBuffer)]\n" ++
  "ZSTD.ZSTD_decompressStream.restype = ctypes.c_size_t\n" ++
  "ZSTD.ZSTD_isError.argtypes = [ctypes.c_size_t]\n" ++
  "ZSTD.ZSTD_isError.restype = ctypes.c_uint\n" ++
  "ZSTD.ZSTD_getErrorName.argtypes = [ctypes.c_size_t]\n" ++
  "ZSTD.ZSTD_getErrorName.restype = ctypes.c_char_p\n" ++
  "def fail_kind(out_len, cap):\n" ++
  "    return (3 if cap is not None and out_len > cap else 2, b'')\n" ++
  "def step_limit(out_len, cap):\n" ++
  "    if cap is not None and out_len <= cap and cap < MAX_ORACLE:\n" ++
  "        return cap + 1 - out_len\n" ++
  "    return MAX_ORACLE + 1 - out_len\n" ++
  "def parse_gzip_header(data, pos):\n" ++
  "    n = len(data)\n" ++
  "    if n - pos < 10 or data[pos:pos + 3] != b'\\x1f\\x8b\\x08':\n" ++
  "        return None\n" ++
  "    flg = data[pos + 3]\n" ++
  "    if (flg & 0xE0) != 0:\n" ++
  "        return None\n" ++
  "    cur = pos + 10\n" ++
  "    if flg & 0x04:\n" ++
  "        if cur + 2 > n:\n" ++
  "            return None\n" ++
  "        xlen = struct.unpack_from('<H', data, cur)[0]\n" ++
  "        cur += 2 + xlen\n" ++
  "        if cur > n:\n" ++
  "            return None\n" ++
  "    if flg & 0x08:\n" ++
  "        end = data.find(0, cur)\n" ++
  "        if end < 0:\n" ++
  "            return None\n" ++
  "        cur = end + 1\n" ++
  "    if flg & 0x10:\n" ++
  "        end = data.find(0, cur)\n" ++
  "        if end < 0:\n" ++
  "            return None\n" ++
  "        cur = end + 1\n" ++
  "    if flg & 0x02:\n" ++
  "        if cur + 2 > n:\n" ++
  "            return None\n" ++
  "        if struct.unpack_from('<H', data, cur)[0] != (zlib.crc32(data[pos:cur]) & 0xFFFF):\n" ++
  "            return None\n" ++
  "        cur += 2\n" ++
  "    return cur\n" ++
  "def dec_gzip(data, cap):\n" ++
  "    n = len(data)\n" ++
  "    if n == 0:\n" ++
  "        return (2, b'')\n" ++
  "    pos = 0\n" ++
  "    out = bytearray()\n" ++
  "    while pos < n:\n" ++
  "        cur = parse_gzip_header(data, pos)\n" ++
  "        if cur is None:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        d = zlib.decompressobj(-zlib.MAX_WBITS)\n" ++
  "        chunk_in = data[cur:]\n" ++
  "        crc = 0\n" ++
  "        mlen = 0\n" ++
  "        try:\n" ++
  "            while True:\n" ++
  "                if len(out) >= MAX_ORACLE + 1:\n" ++
  "                    raise RuntimeError('gzip oracle size limit exceeded')\n" ++
  "                piece = d.decompress(chunk_in, step_limit(len(out), cap))\n" ++
  "                if piece:\n" ++
  "                    out.extend(piece)\n" ++
  "                    crc = zlib.crc32(piece, crc)\n" ++
  "                    mlen = (mlen + len(piece)) & 0xFFFFFFFF\n" ++
  "                if d.eof:\n" ++
  "                    break\n" ++
  "                if d.unconsumed_tail:\n" ++
  "                    chunk_in = d.unconsumed_tail\n" ++
  "                elif piece:\n" ++
  "                    chunk_in = b''\n" ++
  "                else:\n" ++
  "                    break\n" ++
  "        except zlib.error:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        if not d.eof or len(d.unused_data) < 8:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        trl_off = n - len(d.unused_data)\n" ++
  "        exp_crc, exp_len = struct.unpack_from('<II', data, trl_off)\n" ++
  "        if (crc & 0xFFFFFFFF) != exp_crc or mlen != exp_len:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        pos = trl_off + 8\n" ++
  "    if cap is not None and len(out) > cap:\n" ++
  "        return (1, b'')\n" ++
  "    return (0, bytes(out))\n" ++
  "def dec_xz(data, cap):\n" ++
  "    n = len(data)\n" ++
  "    if n == 0:\n" ++
  "        return (2, b'')\n" ++
  "    pos = 0\n" ++
  "    out = bytearray()\n" ++
  "    while pos < n:\n" ++
  "        if pos > 0 and data[pos] == 0:\n" ++
  "            start = pos\n" ++
  "            while pos < n and data[pos] == 0:\n" ++
  "                pos += 1\n" ++
  "            if (pos - start) % 4 != 0:\n" ++
  "                return fail_kind(len(out), cap)\n" ++
  "            if pos == n:\n" ++
  "                break\n" ++
  "        if n - pos < 12 or data[pos:pos + 6] != b'\\xfd7zXZ\\x00' or data[pos + 6] != 0 or data[pos + 7] not in XZ_CHECKS:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        d = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)\n" ++
  "        chunk_in = data[pos:]\n" ++
  "        try:\n" ++
  "            while True:\n" ++
  "                if len(out) >= MAX_ORACLE + 1:\n" ++
  "                    raise RuntimeError('xz oracle size limit exceeded')\n" ++
  "                out.extend(d.decompress(chunk_in, max_length=step_limit(len(out), cap)))\n" ++
  "                if d.eof or d.needs_input:\n" ++
  "                    break\n" ++
  "                chunk_in = b''\n" ++
  "        except lzma.LZMAError:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        if not d.eof or not lzma.is_check_supported(d.check):\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        pos = n - len(d.unused_data)\n" ++
  "    if cap is not None and len(out) > cap:\n" ++
  "        return (1, b'')\n" ++
  "    return (0, bytes(out))\n" ++
  "def check_zstd_data_header(data, pos):\n" ++
  "    n = len(data)\n" ++
  "    if pos + 5 > n:\n" ++
  "        return False\n" ++
  "    fhd = data[pos + 4]\n" ++
  "    if (fhd & 0x08) != 0:\n" ++
  "        return False\n" ++
  "    fcs_flag = fhd >> 6\n" ++
  "    single_seg = (fhd & 0x20) != 0\n" ++
  "    dict_bytes = (0, 1, 2, 4)[fhd & 0x03]\n" ++
  "    wnd_bytes = 0 if single_seg else 1\n" ++
  "    fcs_bytes = (1 if single_seg else 0, 2, 4, 8)[fcs_flag]\n" ++
  "    fcs_pos = pos + 5 + wnd_bytes + dict_bytes\n" ++
  "    if fcs_pos + fcs_bytes > n:\n" ++
  "        return False\n" ++
  "    if single_seg:\n" ++
  "        if fcs_flag == 2:\n" ++
  "            return struct.unpack_from('<I', data, fcs_pos)[0] <= ZSTD_MAX_WINDOW_BYTES\n" ++
  "        if fcs_flag == 3:\n" ++
  "            return struct.unpack_from('<Q', data, fcs_pos)[0] <= ZSTD_MAX_WINDOW_BYTES\n" ++
  "        return True\n" ++
  "    return data[pos + 5] <= ZSTD_MAX_WINDOW_DESC\n" ++
  "def dec_zstd(data, cap):\n" ++
  "    n = len(data)\n" ++
  "    if n == 0:\n" ++
  "        return (2, b'')\n" ++
  "    dstream = ZSTD.ZSTD_createDStream()\n" ++
  "    if not dstream:\n" ++
  "        raise RuntimeError('ZSTD_createDStream failed')\n" ++
  "    try:\n" ++
  "        init_rc = ZSTD.ZSTD_initDStream(dstream)\n" ++
  "        if ZSTD.ZSTD_isError(init_rc):\n" ++
  "            raise RuntimeError(ZSTD.ZSTD_getErrorName(init_rc).decode('ascii', 'replace'))\n" ++
  "        src_buf = (ctypes.c_char * n).from_buffer_copy(data)\n" ++
  "        in_buf = ZstdInBuffer(ctypes.addressof(src_buf), n, 0)\n" ++
  "        dst_cap = 65536\n" ++
  "        dst_buf = ctypes.create_string_buffer(dst_cap)\n" ++
  "        dst_addr = ctypes.addressof(dst_buf)\n" ++
  "        out = bytearray()\n" ++
  "        at_frame_start = True\n" ++
  "        while True:\n" ++
  "            if at_frame_start:\n" ++
  "                pos = in_buf.pos\n" ++
  "                if pos == n:\n" ++
  "                    break\n" ++
  "                if pos + 8 > n:\n" ++
  "                    return fail_kind(len(out), cap)\n" ++
  "                b0 = data[pos]\n" ++
  "                if 0x50 <= b0 <= 0x5F and data[pos + 1:pos + 4] == b'\\x2a\\x4d\\x18':\n" ++
  "                    skip_sz = struct.unpack_from('<I', data, pos + 4)[0]\n" ++
  "                    nxt = pos + 8 + skip_sz\n" ++
  "                    if nxt > n:\n" ++
  "                        return fail_kind(len(out), cap)\n" ++
  "                    in_buf.pos = nxt\n" ++
  "                    continue\n" ++
  "                if data[pos:pos + 4] != b'\\x28\\xb5\\x2f\\xfd' or not check_zstd_data_header(data, pos):\n" ++
  "                    return fail_kind(len(out), cap)\n" ++
  "                at_frame_start = False\n" ++
  "            want = step_limit(len(out), cap)\n" ++
  "            if want <= 0:\n" ++
  "                raise RuntimeError('zstd oracle size limit exceeded')\n" ++
  "            out_buf = ZstdOutBuffer(dst_addr, min(dst_cap, want), 0)\n" ++
  "            prev_in = in_buf.pos\n" ++
  "            rc = ZSTD.ZSTD_decompressStream(dstream, ctypes.byref(out_buf), ctypes.byref(in_buf))\n" ++
  "            if out_buf.pos:\n" ++
  "                out.extend(dst_buf.raw[:out_buf.pos])\n" ++
  "            if ZSTD.ZSTD_isError(rc):\n" ++
  "                return fail_kind(len(out), cap)\n" ++
  "            if rc == 0:\n" ++
  "                at_frame_start = True\n" ++
  "                if in_buf.pos == n:\n" ++
  "                    break\n" ++
  "            elif in_buf.pos == prev_in and out_buf.pos == 0:\n" ++
  "                return fail_kind(len(out), cap)\n" ++
  "        if cap is not None and len(out) > cap:\n" ++
  "            return (1, b'')\n" ++
  "        return (0, bytes(out))\n" ++
  "    finally:\n" ++
  "        ZSTD.ZSTD_freeDStream(dstream)\n" ++
  "buf = sys.stdin.buffer.read()\n" ++
  "count = struct.unpack_from('>I', buf, 0)[0]\n" ++
  "off = 4\n" ++
  "resp = bytearray()\n" ++
  "for _ in range(count):\n" ++
  "    tag, raw_cap, size = struct.unpack_from('>BQI', buf, off)\n" ++
  "    off += 13\n" ++
  "    item = buf[off:off + size]\n" ++
  "    off += size\n" ++
  "    cap = None if raw_cap == UNBOUNDED else raw_cap\n" ++
  "    if tag == 0:\n" ++
  "        kind, plain = dec_zstd(item, cap)\n" ++
  "    elif tag == 1:\n" ++
  "        kind, plain = dec_xz(item, cap)\n" ++
  "    else:\n" ++
  "        kind, plain = dec_gzip(item, cap)\n" ++
  "    resp.append(kind)\n" ++
  "    if kind == 0:\n" ++
  "        resp.extend(struct.pack('>I', len(plain)))\n" ++
  "        resp.extend(plain)\n" ++
  "sys.stdout.buffer.write(resp)\n"

private def pyFixturesScript : String :=
  pyLoadZstd ++
  "import io, lzma, struct, sys, zipfile, zlib\n" ++
  "ZSTD = load_zstd()\n" ++
  "ZSTD.ZSTD_compressBound.argtypes = [ctypes.c_size_t]\n" ++
  "ZSTD.ZSTD_compressBound.restype = ctypes.c_size_t\n" ++
  "ZSTD.ZSTD_compress.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]\n" ++
  "ZSTD.ZSTD_compress.restype = ctypes.c_size_t\n" ++
  "ZSTD.ZSTD_isError.argtypes = [ctypes.c_size_t]\n" ++
  "ZSTD.ZSTD_isError.restype = ctypes.c_uint\n" ++
  "ZSTD.ZSTD_getErrorName.argtypes = [ctypes.c_size_t]\n" ++
  "ZSTD.ZSTD_getErrorName.restype = ctypes.c_char_p\n" ++
  "def mk_zstd(data):\n" ++
  "    bound = ZSTD.ZSTD_compressBound(len(data))\n" ++
  "    dst = ctypes.create_string_buffer(bound)\n" ++
  "    src = (ctypes.c_char * len(data)).from_buffer_copy(data) if data else None\n" ++
  "    src_ptr = ctypes.addressof(src) if src is not None else 0\n" ++
  "    rc = ZSTD.ZSTD_compress(ctypes.addressof(dst), bound, src_ptr, len(data), 3)\n" ++
  "    if ZSTD.ZSTD_isError(rc):\n" ++
  "        raise RuntimeError(ZSTD.ZSTD_getErrorName(rc).decode('ascii', 'replace'))\n" ++
  "    return dst.raw[:rc]\n" ++
  "def mk_gzip(data, flags=0):\n" ++
  "    hdr = bytearray([0x1F, 0x8B, 0x08, flags, 0, 0, 0, 0, 0, 3])\n" ++
  "    if flags & 0x04:\n" ++
  "        hdr.extend(struct.pack('<H', 3) + b'xyz')\n" ++
  "    if flags & 0x08:\n" ++
  "        hdr.extend(b'sample.bin\\x00')\n" ++
  "    if flags & 0x10:\n" ++
  "        hdr.extend(b'header comment\\x00')\n" ++
  "    if flags & 0x02:\n" ++
  "        hdr.extend(struct.pack('<H', zlib.crc32(hdr) & 0xFFFF))\n" ++
  "    co = zlib.compressobj(6, zlib.DEFLATED, -15)\n" ++
  "    body = co.compress(data) + co.flush()\n" ++
  "    trl = struct.pack('<II', zlib.crc32(data) & 0xFFFFFFFF, len(data) & 0xFFFFFFFF)\n" ++
  "    return bytes(hdr) + body + trl\n" ++
  "def mk_gzip_stored(data):\n" ++
  "    hdr = bytes([0x1F, 0x8B, 0x08, 0, 0, 0, 0, 0, 0, 3])\n" ++
  "    blk = bytes([0x01]) + struct.pack('<HH', len(data), len(data) ^ 0xFFFF) + data\n" ++
  "    trl = struct.pack('<II', zlib.crc32(data) & 0xFFFFFFFF, len(data) & 0xFFFFFFFF)\n" ++
  "    return hdr + blk + trl\n" ++
  "full_hdr = mk_gzip(b'hello header', 0x1F)\n" ++
  "bad_hcrc = bytearray(full_hdr)\n" ++
  "bad_hcrc[10 + 5 + 11 + 15 + 1] ^= 1\n" ++
  "stored = mk_gzip_stored(b'stored block payload')\n" ++
  "dyn_src = (b'alpha beta gamma delta 0123456789\\n' * 64)\n" ++
  "dyn = mk_gzip(dyn_src, 0)\n" ++
  "raw_zlib = zlib.compress(b'hello')\n" ++
  "zbuf = io.BytesIO()\n" ++
  "with zipfile.ZipFile(zbuf, 'w', compression=zipfile.ZIP_DEFLATED) as zf:\n" ++
  "    zf.writestr('a', b'world')\n" ++
  "pkzip = zbuf.getvalue()\n" ++
  "res_flg = bytearray(mk_gzip(b'hello', 0))\n" ++
  "res_flg[3] |= 0x20\n" ++
  "legacy_lzma = lzma.compress(b'hello', format=lzma.FORMAT_ALONE)\n" ++
  "gz_cap65_crc = bytearray(mk_gzip(b'A' * 65, 0))\n" ++
  "gz_cap65_crc[-5] ^= 1\n" ++
  "gz_cap65_isize = bytearray(mk_gzip(b'A' * 65, 0))\n" ++
  "gz_cap65_isize[-1] ^= 1\n" ++
  "xz_flags2 = bytes([0x00, 0x02])\n" ++
  "xz_hdr2 = b'\\xfd7zXZ\\x00' + xz_flags2 + struct.pack('<I', zlib.crc32(xz_flags2) & 0xFFFFFFFF)\n" ++
  "xz_idx_body = b'\\x00\\x00\\x00\\x00'\n" ++
  "xz_idx2 = xz_idx_body + struct.pack('<I', zlib.crc32(xz_idx_body) & 0xFFFFFFFF)\n" ++
  "xz_ftr_body = struct.pack('<I', 1) + xz_flags2\n" ++
  "xz_check2 = xz_hdr2 + xz_idx2 + struct.pack('<I', zlib.crc32(xz_ftr_body) & 0xFFFFFFFF) + xz_ftr_body + b'YZ'\n" ++
  "xz_check2_big = bytearray(lzma.compress(b'A' * 8192, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC32))\n" ++
  "xz_check2_big[7] = 0x02\n" ++
  "xz_check2_big[8:12] = struct.pack('<I', zlib.crc32(xz_check2_big[6:8]) & 0xFFFFFFFF)\n" ++
  "xz_check2_big[-3] = 0x02\n" ++
  "xz_check2_big[-12:-8] = struct.pack('<I', zlib.crc32(xz_check2_big[-8:-2]) & 0xFFFFFFFF)\n" ++
  "raw = sys.stdin.buffer.read()\n" ++
  "n = struct.unpack_from('>I', raw, 0)[0]\n" ++
  "off = 4\n" ++
  "payloads = []\n" ++
  "for _ in range(n):\n" ++
  "    sz = struct.unpack_from('>I', raw, off)[0]\n" ++
  "    off += 4\n" ++
  "    payloads.append(raw[off:off + sz])\n" ++
  "    off += sz\n" ++
  "items = [full_hdr, bytes(bad_hcrc), stored, dyn_src, dyn, raw_zlib, pkzip, bytes(res_flg), legacy_lzma, bytes(gz_cap65_crc), bytes(gz_cap65_isize), xz_check2, bytes(xz_check2_big)]\n" ++
  "for p in payloads:\n" ++
  "    items.append(mk_gzip(p, 0))\n" ++
  "for p in payloads:\n" ++
  "    items.append(lzma.compress(p, format=lzma.FORMAT_XZ))\n" ++
  "for p in payloads:\n" ++
  "    items.append(mk_zstd(p))\n" ++
  "out = bytearray(struct.pack('>I', len(items)))\n" ++
  "for it in items:\n" ++
  "    out.extend(struct.pack('>I', len(it)))\n" ++
  "    out.extend(it)\n" ++
  "sys.stdout.buffer.write(out)\n"

private def encodeByteArrayVec (xs : Array ByteArray) : ByteArray :=
  xs.foldl (init := pushU32BE ByteArray.empty xs.size) fun acc x =>
    pushU32BE acc x.size ++ x

private def decodeByteArrayVec (bs : ByteArray) : IO (Array ByteArray) := do
  let some count := readU32BE bs 0
    | throw (IO.userError "truncated fixture vector header")
  let mut off := 4
  let mut out := Array.emptyWithCapacity count
  for _ in [:count] do
    let some sz := readU32BE bs off
      | throw (IO.userError "truncated fixture entry header")
    off := off + 4
    assertTrue "truncated fixture entry body" (off + sz ≤ bs.size)
    out := out.push (bs.extract off (off + sz))
    off := off + sz
  assertTrue "trailing bytes in fixture vector" (off == bs.size)
  pure out

private abbrev DecodeKey := UInt8 × UInt64 × ByteArray

private def batchDecode (keys : Array DecodeKey) : IO (Std.HashMap DecodeKey DecodeOutcome) := do
  if keys.isEmpty then
    return {}
  let mut req := pushU32BE ByteArray.empty keys.size
  for (tag, cap, data) in keys do
    req := pushU32BE (pushU64BE (req.push tag) cap) data.size ++ data
  let resp ← runPython pyDecodeScript req
  let mut off := 0
  let mut table : Std.HashMap DecodeKey DecodeOutcome := {}
  for key in keys do
    if h : off < resp.size then
      let kind := resp[off]
      off := off + 1
      match kind with
      | 0 =>
        let some sz := readU32BE resp off
          | throw (IO.userError "truncated python oracle ok length")
        off := off + 4
        assertTrue "truncated python oracle ok body" (off + sz ≤ resp.size)
        let plain := resp.extract off (off + sz)
        off := off + sz
        table := table.insert key (.ok plain)
      | 1 => table := table.insert key .exceedsLimit
      | 2 => table := table.insert key .corrupt
      | 3 => table := table.insert key .corruptAfterLimit
      | _ => throw (IO.userError s!"unknown python oracle tag {kind}")
    else
      throw (IO.userError "truncated python oracle response")
  assertTrue "trailing bytes in python oracle response" (off == resp.size)
  pure table

private structure TraceEntry where
  label : String
  op : Op
  elapsedNs : Nat
  out : Outcome

private def execOp (op : Op) : IO (Nat × Outcome) := do
  let t0 ← IO.monoNanosNow
  let out ← match op with
    | .compress c input => compress c input
    | .decompress c input => decompress c input
    | .compressWith c opts input => compressWith c opts input
    | .decompressWith c opts input => decompressWith c opts input
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, out)

private def fmtOutcome : Outcome → String
  | .ok bs => s!"ok({bs.size} bytes)"
  | .error e => s!"error({repr e})"

private def fmtDecodeOutcome : DecodeOutcome → String
  | .ok bs => s!"ok({bs.size} bytes)"
  | .exceedsLimit => "exceedsLimit"
  | .corruptAfterLimit => "corruptAfterLimit"
  | .corrupt => "corrupt"

private def opDecodeQuery? (op : Op) (out : Outcome) : Option DecodeKey :=
  let checkCompress (c : Codec) (opts : CompressOptions) (input : ByteArray) :=
    if validCompressInput c opts input then
      match out with
      | .ok comp => some (codecTag c, unboundedCapTag, comp)
      | .error _ => none
    else
      none
  let checkDecompress (c : Codec) (opts : DecompressOptions) (input : ByteArray) :=
    if validDecompressInput opts input then
      match out with
      | .error .timedOut | .error .commandFailed => none
      | _ => some (codecTag c, capKey opts.maxOutputBytes, input)
    else
      none
  match op with
  | .compress c input => checkCompress c {} input
  | .compressWith c opts input => checkCompress c opts input
  | .decompress c input => checkDecompress c {} input
  | .decompressWith c opts input => checkDecompress c opts input

private def normalMaxWorkNs : Nat := 5_000_000_000

private def parseProcStatChild? (bs : ByteArray) : Option (Bool × Nat) :=
  let rec findRParen : Nat → Option Nat
    | 0 => none
    | i + 1 =>
      if h : i < bs.size then
        if bs[i] == 0x29 then some i else findRParen i
      else
        none
  let rec readNat : Nat → Nat → Nat → Nat → Option Nat
    | 0, _, acc, digits => if digits > 0 then some acc else none
    | rem + 1, pos, acc, digits =>
      if h : pos < bs.size then
        let b := bs[pos]
        if 0x30 ≤ b && b ≤ 0x39 then
          readNat rem (pos + 1) (acc * 10 + (b - 0x30).toNat) (digits + 1)
        else if digits > 0 then
          some acc
        else
          none
      else if digits > 0 then
        some acc
      else
        none
  match findRParen bs.size with
  | none => none
  | some rp =>
    if h : rp + 4 ≤ bs.size then
      if bs[rp + 1] == 0x20 && bs[rp + 3] == 0x20 then
        let isZombie := bs[rp + 2] == 0x5A
        (readNat (bs.size - (rp + 4)) (rp + 4) 0 0).map (isZombie, ·)
      else
        none
    else
      none

private def snapshotWorld : IO LeanSweProofs.World := do
  let mut nodes : Std.HashMap AbsPath Node := ({} : Std.HashMap AbsPath Node).insert .root (.dir 0o755)
  for entry in ← (← IO.currentDir).readDir do
    let seg := entry.fileName.toUTF8
    if AbsPath.isValidSegment seg then
      nodes := nodes.insert ⟨[seg]⟩ (.file ByteArray.empty 0o644)
  let selfPid := (← IO.Process.getPID).toNat
  let mut table : Std.HashMap Pid Proc := ({} : Std.HashMap Pid Proc).insert selfPid {}
  for entry in ← ("/proc" : System.FilePath).readDir do
    if let some pid := entry.fileName.toNat? then
      if pid != selfPid then
        try
          let raw ← IO.FS.readBinFile (entry.path / "stat")
          if let some (zombie, ppid) := parseProcStatChild? raw then
            if ppid == selfPid then
              table := table.insert pid { zombie }
        catch _ =>
          pure ()
  pure { fs := { nodes }, procs := { self := selfPid, table } }

private def verifyTraces (seed : UInt64) (wBefore wAfter : LeanSweProofs.World)
    (traces : Array TraceEntry) : IO Unit := do
  let mut seen : Std.HashMap DecodeKey Unit := {}
  let mut unique : Array DecodeKey := #[]
  for tr in traces do
    if let some key := opDecodeQuery? tr.op tr.out then
      if !seen.contains key then
        seen := seen.insert key ()
        unique := unique.push key
  let mut table ← batchDecode unique
  let mut unbounded : Array DecodeKey := #[]
  for (tag, cap, data) in unique do
    if cap != unboundedCapTag && table.get? (tag, cap, data) == some .corruptAfterLimit then
      let uk := (tag, unboundedCapTag, data)
      if !seen.contains uk then
        seen := seen.insert uk ()
        unbounded := unbounded.push uk
  if !unbounded.isEmpty then
    for (k, v) in (← batchDecode unbounded).toList do
      table := table.insert k v
  let lookup (c : Codec) (cap : Option Nat) (bs : ByteArray) : DecodeOutcome :=
    table.getD (codecTag c, capKey cap, bs) .corrupt
  let env : Env := {
    available := fun _ => true
    decode := lookup
    decodeZstdBaseline := lookup .zstd none
    maxWorkNs := some normalMaxWorkNs
  }
  for tr in traces do
    if !step env wBefore wAfter tr.elapsedNs tr.op tr.out then
      let oracleInfo := match opDecodeQuery? tr.op tr.out with
        | none => "none"
        | some key => fmtDecodeOutcome (table.getD key .corrupt)
      throw (IO.userError
        s!"{tr.label} seed={seed} elapsedNs={tr.elapsedNs}: model rejected {fmtOutcome tr.out} (oracle={oracleInfo})")

private def recordOp (traces : IO.Ref (Array TraceEntry)) (label : String)
    (op : Op) : IO Outcome := do
  let (elapsedNs, out) ← execOp op
  traces.modify (·.push { label, op, elapsedNs, out })
  pure out

private def expectOk (traces : IO.Ref (Array TraceEntry)) (label : String)
    (op : Op) : IO ByteArray := do
  match ← recordOp traces label op with
  | .ok bs => pure bs
  | .error e => throw (IO.userError s!"{label}: expected ok, got error {repr e}")

private def expectOkEq (traces : IO.Ref (Array TraceEntry)) (label : String)
    (op : Op) (expected : ByteArray) : IO Unit := do
  let got ← expectOk traces label op
  assertTrue s!"{label}: payload mismatch (got {got.size} bytes, expected {expected.size})"
    (got == expected)

private def isErr (out : Outcome) (expected : CompressError) : Bool :=
  match out with
  | .error e => e == expected
  | .ok _ => false

private def expectErr (traces : IO.Ref (Array TraceEntry)) (label : String)
    (op : Op) (expected : CompressError) : IO Unit := do
  match ← recordOp traces label op with
  | .error e =>
    assertTrue s!"{label}: expected error {repr expected}, got {repr e}" (e == expected)
  | .ok bs =>
    throw (IO.userError s!"{label}: expected error {repr expected}, got ok({bs.size} bytes)")

private def invalidLevelValues : Codec → Array Nat
  | .zstd => #[0, 20, 99]
  | .xz => #[10, 42]
  | .gzip => #[0, 10, 42]

private def invalidThreadValues : Codec → Array Nat
  | .zstd => #[UInt32.size, UInt32.size + 1]
  | .xz => #[16385, 65536]
  | .gzip => #[0, 1, 2]

private def boundaryLevelValues : Codec → Array Nat
  | .zstd => #[1, 19]
  | .xz => #[0, 9]
  | .gzip => #[1, 9]

private def runDirectedChecks (seed : UInt64) (rng0 : Rng) :
    IO (Rng × Array (Array (ByteArray × ByteArray))) := do
  let wBefore ← snapshotWorld
  let traces ← IO.mkRef (#[] : Array TraceEntry)
  let hi := "hello".toUTF8
  let sample := "hello world".toUTF8
  let mut rng := rng0
  for codec in allCodecs do
    let name := codecName codec
    expectErr traces s!"invalid.{name}.comp.timeout0"
      (.compressWith codec { timeoutMs := some 0 } hi) .invalidInput
    expectErr traces s!"invalid.{name}.decomp.timeout0"
      (.decompressWith codec { timeoutMs := some 0 } hi) .invalidInput
    expectErr traces s!"invalid.{name}.comp.maxOut0"
      (.compressWith codec { maxOutputBytes := some 0 } hi) .invalidInput
    expectErr traces s!"invalid.{name}.decomp.maxOut0"
      (.decompressWith codec { maxOutputBytes := some 0 } hi) .invalidInput
    expectErr traces s!"invalid.{name}.comp.maxIn"
      (.compressWith codec { maxInputBytes := some 4 } hi) .invalidInput
    expectErr traces s!"invalid.{name}.decomp.maxIn"
      (.decompressWith codec { maxInputBytes := some 4 } hi) .invalidInput
    for lv in invalidLevelValues codec do
      expectErr traces s!"invalid.{name}.level.{lv}"
        (.compressWith codec { level := some lv } hi) .invalidInput
    for th in invalidThreadValues codec do
      expectErr traces s!"invalid.{name}.threads.{th}"
        (.compressWith codec { threads := some th } hi) .invalidInput
    let compEmpty ← expectOk traces s!"empty.{name}.comp" (.compress codec ByteArray.empty)
    expectOkEq traces s!"empty.{name}.decomp" (.decompress codec compEmpty) ByteArray.empty
    expectOkEq traces s!"bound.{name}.comp.emptyExact"
      (.compressWith codec { maxOutputBytes := some compEmpty.size } ByteArray.empty) compEmpty
    assertTrue s!"{name}: compressed empty must be non-empty" (compEmpty.size > 1)
    expectErr traces s!"bound.{name}.comp.emptyMinus1"
      (.compressWith codec { maxOutputBytes := some (compEmpty.size - 1) } ByteArray.empty)
      .outputTooLarge
    let compSample ← expectOk traces s!"bound.{name}.comp.sample"
      (.compressWith codec { maxInputBytes := some sample.size } sample)
    expectOkEq traces s!"bound.{name}.comp.exact"
      (.compressWith codec { maxOutputBytes := some compSample.size } sample) compSample
    expectErr traces s!"bound.{name}.comp.minus1"
      (.compressWith codec { maxOutputBytes := some (compSample.size - 1) } sample)
      .outputTooLarge
    expectOkEq traces s!"bound.{name}.decomp.exact"
      (.decompressWith codec { maxInputBytes := some compSample.size, maxOutputBytes := some sample.size } compSample)
      sample
    expectErr traces s!"bound.{name}.decomp.minus1"
      (.decompressWith codec { maxOutputBytes := some (sample.size - 1) } compSample)
      .outputTooLarge
    for lv in boundaryLevelValues codec do
      let cLv ← expectOk traces s!"level.{name}.{lv}.comp"
        (.compressWith codec { level := some lv } sample)
      expectOkEq traces s!"level.{name}.{lv}.decomp" (.decompress codec cLv) sample
    if codec != .gzip then
      for th in #[0, 1] do
        let cTh ← expectOk traces s!"threads.{name}.{th}.comp"
          (.compressWith codec { threads := some th } sample)
        expectOkEq traces s!"threads.{name}.{th}.decomp" (.decompress codec cTh) sample
    let cUnbounded ← expectOk traces s!"unbounded.{name}.comp"
      (.compressWith codec { timeoutMs := none, maxOutputBytes := none } sample)
    expectOkEq traces s!"unbounded.{name}.decomp"
      (.decompressWith codec { timeoutMs := none, maxOutputBytes := none } cUnbounded) sample
    let cHuge ← expectOk traces s!"hugeOpts.{name}.comp"
      (.compressWith codec { timeoutMs := some UInt64.size, maxOutputBytes := some (UInt64.size - 10) } hi)
    expectOkEq traces s!"hugeOpts.{name}.decomp"
      (.decompressWith codec { timeoutMs := some UInt64.size, maxOutputBytes := some (UInt64.size - 10) } cHuge) hi
    let bombPlain := repByte (1024 * 1024) 0
    let bombComp ← expectOk traces s!"bomb.{name}.comp" (.compress codec bombPlain)
    let wBomb0 ← snapshotWorld
    expectErr traces s!"bomb.{name}.decomp"
      (.decompressWith codec { maxOutputBytes := some 64 } bombComp) .outputTooLarge
    let wBomb1 ← snapshotWorld
    assertTrue s!"bomb.{name}: world child count changed after outputTooLarge"
      (wBomb1.procs.table.size == wBomb0.procs.table.size)
    assertTrue s!"bomb.{name}: cwd entry count changed after outputTooLarge"
      (wBomb1.fs.nodes.size == wBomb0.fs.nodes.size)
    let bombTrunc := bombComp.extract 0 (bombComp.size - 1)
    let bombBadTrailer := flipBit bombComp (bombComp.size - 1) 0
    match codec with
    | .gzip | .zstd =>
      expectErr traces s!"bomb.{name}.trunc"
        (.decompressWith codec { maxOutputBytes := some 64 } bombTrunc) .corruptData
      expectErr traces s!"bomb.{name}.badTrailer"
        (.decompressWith codec { maxOutputBytes := some 64 } bombBadTrailer) .outputTooLarge
    | .xz =>
      let truncOut ← recordOp traces "bomb.xz.trunc"
        (.decompressWith .xz { maxOutputBytes := some 64 } bombTrunc)
      assertTrue s!"bomb.xz.trunc: expected outputTooLarge or corruptData, got {fmtOutcome truncOut}"
        (isErr truncOut .outputTooLarge || isErr truncOut .corruptData)
      let badTrailerOut ← recordOp traces "bomb.xz.badTrailer"
        (.decompressWith .xz { maxOutputBytes := some 64 } bombBadTrailer)
      assertTrue s!"bomb.xz.badTrailer: expected outputTooLarge or corruptData, got {fmtOutcome badTrailerOut}"
        (isErr badTrailerOut .outputTooLarge || isErr badTrailerOut .corruptData)
    let (rand64, nextRng) := rng.nextBytes 65536
    rng := nextRng
    let comp64 ← expectOk traces s!"incomp64k.{name}.comp" (.compress codec rand64)
    assertTrue s!"incomp64k.{name}: size {comp64.size} not below bound {maxEncodedBound 65536}"
      (comp64.size < maxEncodedBound 65536)
    expectOkEq traces s!"incomp64k.{name}.decomp" (.decompress codec comp64) rand64
    expectErr traces s!"corrupt.{name}.empty" (.decompress codec ByteArray.empty) .corruptData
    expectErr traces s!"corrupt.{name}.garbage"
      (.decompress codec "not a valid compressed stream".toUTF8) .corruptData
    expectErr traces s!"corrupt.{name}.tinyCapGarbage"
      (.decompressWith codec { maxOutputBytes := some 1 } "not valid".toUTF8) .corruptData
  let zHi ← expectOk traces "ref.zstd.hi" (.compress .zstd hi)
  let xHi ← expectOk traces "ref.xz.hi" (.compress .xz hi)
  let gHi ← expectOk traces "ref.gzip.hi" (.compress .gzip hi)
  let zNoCheckRes ← runProgram "/usr/bin/zstd" "/bin/zstd"
    #["-c", "-q", "--no-progress", "--no-check"] hi
  assertTrue "zstd --no-check failed" (zNoCheckRes.status == .exited 0)
  expectOkEq traces "zstd.nocheck" (.decompress .zstd zNoCheckRes.stdout) hi
  let zRle ← expectOk traces "zstd.rle.comp" (.compress .zstd (repByte 1024 0x41))
  expectOkEq traces "zstd.rle.decomp" (.decompress .zstd zRle) (repByte 1024 0x41)
  for (codec, blob) in #[(Codec.zstd, zHi), (Codec.xz, xHi), (Codec.gzip, gHi)] do
    let name := codecName codec
    for cut in #[1, 3, 10, blob.size / 2, blob.size - 1] do
      if cut < blob.size then
        expectErr traces s!"corrupt.{name}.trunc.{cut}"
          (.decompress codec (blob.extract 0 cut)) .corruptData
    for idx in #[0, 1, 2, blob.size / 2, blob.size - 1] do
      if idx < blob.size then
        expectErr traces s!"corrupt.{name}.flip.{idx}"
          (.decompress codec (flipBit blob idx 0)) .corruptData
    expectErr traces s!"corrupt.{name}.trailingGarbage"
      (.decompress codec (blob ++ "x".toUTF8)) .corruptData
  let (rand37, rng1) := rng.nextBytes 37
  let (rand1024, rng2) := rng1.nextBytes 1024
  rng := rng2
  let allBytes := ByteArray.mk (Array.ofFn (n := 256) fun i => i.val.toUInt8)
  let interopPayloads : Array ByteArray := #[
    ByteArray.empty,
    ByteArray.mk #[0],
    "A".toUTF8,
    allBytes,
    concatBytes (Array.replicate 128 "abcd".toUTF8),
    rand37,
    rand1024
  ]
  let rawFixtures ← runPython pyFixturesScript (encodeByteArrayVec interopPayloads)
  let fixtures ← decodeByteArrayVec rawFixtures
  let pCount := interopPayloads.size
  assertTrue "unexpected fixture count" (fixtures.size == 13 + 3 * pCount)
  let gzipFullHdr := fixtures.getD 0 ByteArray.empty
  let gzipBadHcrc := fixtures.getD 1 ByteArray.empty
  let gzipStored := fixtures.getD 2 ByteArray.empty
  let gzipDynSrc := fixtures.getD 3 ByteArray.empty
  let gzipDyn := fixtures.getD 4 ByteArray.empty
  let rawZlib := fixtures.getD 5 ByteArray.empty
  let pkzip := fixtures.getD 6 ByteArray.empty
  let gzipReservedFlg := fixtures.getD 7 ByteArray.empty
  let legacyLzma := fixtures.getD 8 ByteArray.empty
  let gzipCap65BadCrc := fixtures.getD 9 ByteArray.empty
  let gzipCap65BadIsize := fixtures.getD 10 ByteArray.empty
  let xzUnsupportedCheck2 := fixtures.getD 11 ByteArray.empty
  let xzUnsupportedCheck2Big := fixtures.getD 12 ByteArray.empty
  let cap65Table ← batchDecode #[
    (codecTag .gzip, capKey (some 64), gzipCap65BadCrc),
    (codecTag .gzip, capKey (some 65), gzipCap65BadCrc),
    (codecTag .gzip, capKey none, gzipCap65BadCrc),
    (codecTag .gzip, capKey (some 64), gzipCap65BadIsize),
    (codecTag .gzip, capKey (some 65), gzipCap65BadIsize),
    (codecTag .gzip, capKey none, gzipCap65BadIsize)
  ]
  assertTrue "oracle must classify 65-byte bad-CRC gzip at cap=64 as corruptAfterLimit"
    (cap65Table.get? (codecTag .gzip, capKey (some 64), gzipCap65BadCrc) == some .corruptAfterLimit)
  assertTrue "oracle must classify 65-byte bad-CRC gzip at cap=65 as corrupt"
    (cap65Table.get? (codecTag .gzip, capKey (some 65), gzipCap65BadCrc) == some .corrupt)
  assertTrue "oracle must classify 65-byte bad-CRC gzip without cap as corrupt"
    (cap65Table.get? (codecTag .gzip, capKey none, gzipCap65BadCrc) == some .corrupt)
  assertTrue "oracle must classify 65-byte bad-ISIZE gzip at cap=64 as corruptAfterLimit"
    (cap65Table.get? (codecTag .gzip, capKey (some 64), gzipCap65BadIsize) == some .corruptAfterLimit)
  assertTrue "oracle must classify 65-byte bad-ISIZE gzip at cap=65 as corrupt"
    (cap65Table.get? (codecTag .gzip, capKey (some 65), gzipCap65BadIsize) == some .corrupt)
  assertTrue "oracle must classify 65-byte bad-ISIZE gzip without cap as corrupt"
    (cap65Table.get? (codecTag .gzip, capKey none, gzipCap65BadIsize) == some .corrupt)
  discard <| recordOp traces "gzip.capPlus1BadCrc"
    (.decompressWith .gzip { maxOutputBytes := some 64 } gzipCap65BadCrc)
  discard <| recordOp traces "gzip.capPlus1BadIsize"
    (.decompressWith .gzip { maxOutputBytes := some 64 } gzipCap65BadIsize)
  expectErr traces "xz.unsupportedCheck2" (.decompress .xz xzUnsupportedCheck2) .corruptData
  expectErr traces "xz.unsupportedCheck2Big"
    (.decompressWith .xz { maxOutputBytes := some 64 } xzUnsupportedCheck2Big) .corruptData
  expectErr traces "xz.hiPlusUnsupportedCheck2Big"
    (.decompressWith .xz { maxOutputBytes := some 64 } (xHi ++ xzUnsupportedCheck2Big)) .corruptData
  expectErr traces "xz.hiPad4PlusUnsupportedCheck2Big"
    (.decompressWith .xz { maxOutputBytes := some 64 } (xHi ++ repByte 4 0 ++ xzUnsupportedCheck2Big))
    .corruptData
  expectErr traces "xz.hiPlusUnsupportedCheck2BigTrunc"
    (.decompressWith .xz { maxOutputBytes := some 64 }
      (xHi ++ xzUnsupportedCheck2Big.extract 0 (xzUnsupportedCheck2Big.size - 1)))
    .corruptData
  let x64 ← expectOk traces "ref.xz.64" (.compress .xz (repByte 64 0x42))
  let x8192 ← expectOk traces "ref.xz.8192" (.compress .xz (repByte 8192 0x42))
  expectErr traces "xz.64PlusUnsupportedCheck2Big"
    (.decompressWith .xz { maxOutputBytes := some 64 } (x64 ++ xzUnsupportedCheck2Big)) .corruptData
  expectErr traces "xz.8192PlusUnsupportedCheck2Big"
    (.decompressWith .xz { maxOutputBytes := some 64 } (x8192 ++ xzUnsupportedCheck2Big))
    .outputTooLarge
  expectOkEq traces "gzip.fullHdr" (.decompress .gzip gzipFullHdr) "hello header".toUTF8
  expectErr traces "gzip.badHcrc" (.decompress .gzip gzipBadHcrc) .corruptData
  expectOkEq traces "gzip.stored" (.decompress .gzip gzipStored) "stored block payload".toUTF8
  expectOkEq traces "gzip.dyn" (.decompress .gzip gzipDyn) gzipDynSrc
  expectErr traces "gzip.reservedFlg" (.decompress .gzip gzipReservedFlg) .corruptData
  expectOkEq traces "gzip.concat" (.decompress .gzip (gHi ++ gHi)) "hellohello".toUTF8
  expectErr traces "gzip.trailingZero1" (.decompress .gzip (gHi ++ repByte 1 0)) .corruptData
  expectErr traces "gzip.trailingZero5" (.decompress .gzip (gHi ++ repByte 5 0)) .corruptData
  expectErr traces "gzip.zeroThenMember" (.decompress .gzip (gHi ++ repByte 1 0 ++ gHi)) .corruptData
  expectErr traces "gzip.zeroThenGarbage"
    (.decompress .gzip (gHi ++ ByteArray.mk #[0, 1])) .corruptData
  expectErr traces "gzip.zerosOnly" (.decompress .gzip (repByte 24 0)) .corruptData
  let legacyZTrunc := ByteArray.mk #[0x1F, 0x9D]
  let legacyZShort := ByteArray.mk #[0x1F, 0x9D, 0x90, 0x61]
  let legacyZPad := legacyZShort ++ repByte 20 0
  let oldGzip := ByteArray.mk #[0x1F, 0x9E, 0x08] ++ gHi.extract 3 gHi.size
  expectErr traces "gzip.legacyZShort" (.decompress .gzip legacyZShort) .corruptData
  expectErr traces "gzip.legacyZPad" (.decompress .gzip legacyZPad) .corruptData
  expectErr traces "gzip.hiPlusLegacyZTrunc" (.decompress .gzip (gHi ++ legacyZTrunc)) .corruptData
  expectErr traces "gzip.hiPlusLegacyZShort" (.decompress .gzip (gHi ++ legacyZShort)) .corruptData
  expectErr traces "gzip.hiPlusLegacyZPad" (.decompress .gzip (gHi ++ legacyZPad)) .corruptData
  let packStream := ByteArray.mk #[0x1F, 0x1E, 0x00, 0x00, 0x00, 0x05]
  let lzhStream := ByteArray.mk #[0x1F, 0xA0, 0x00, 0x00]
  expectErr traces "gzip.oldGzip" (.decompress .gzip oldGzip) .corruptData
  expectErr traces "gzip.hiPlusOldGzip" (.decompress .gzip (gHi ++ oldGzip)) .corruptData
  expectErr traces "gzip.pack" (.decompress .gzip packStream) .corruptData
  expectErr traces "gzip.hiPlusPack" (.decompress .gzip (gHi ++ packStream)) .corruptData
  expectErr traces "gzip.lzh" (.decompress .gzip lzhStream) .corruptData
  expectErr traces "gzip.hiPlusLzh" (.decompress .gzip (gHi ++ lzhStream)) .corruptData
  expectErr traces "gzip.pkzip" (.decompress .gzip pkzip) .corruptData
  expectErr traces "gzip.hiPlusPkzip" (.decompress .gzip (gHi ++ pkzip)) .corruptData
  expectErr traces "gzip.rawZlib" (.decompress .gzip rawZlib) .corruptData
  expectErr traces "gzip.crossXz" (.decompress .gzip xHi) .corruptData
  expectErr traces "gzip.crossZstd" (.decompress .gzip zHi) .corruptData
  expectErr traces "gzip.hiPlusXz" (.decompress .gzip (gHi ++ xHi)) .corruptData
  expectErr traces "gzip.hiPlusZstd" (.decompress .gzip (gHi ++ zHi)) .corruptData
  expectOkEq traces "xz.concat" (.decompress .xz (xHi ++ xHi)) "hellohello".toUTF8
  expectOkEq traces "xz.padAfter4" (.decompress .xz (xHi ++ repByte 4 0)) hi
  expectOkEq traces "xz.padBetween4" (.decompress .xz (xHi ++ repByte 4 0 ++ xHi)) "hellohello".toUTF8
  expectOkEq traces "xz.padBetween8After4"
    (.decompress .xz (xHi ++ repByte 8 0 ++ xHi ++ repByte 4 0)) "hellohello".toUTF8
  for k in #[1, 2, 3] do
    expectErr traces s!"xz.padAfter.{k}" (.decompress .xz (xHi ++ repByte k 0)) .corruptData
    expectErr traces s!"xz.padBetween.{k}"
      (.decompress .xz (xHi ++ repByte k 0 ++ xHi)) .corruptData
  expectErr traces "xz.zerosOnly" (.decompress .xz (repByte 8 0)) .corruptData
  expectErr traces "xz.leadingZeros" (.decompress .xz (repByte 4 0 ++ xHi)) .corruptData
  expectErr traces "xz.legacyLzma" (.decompress .xz legacyLzma) .corruptData
  expectErr traces "xz.hiPlusLegacyLzma" (.decompress .xz (xHi ++ legacyLzma)) .corruptData
  expectErr traces "xz.crossGzip" (.decompress .xz gHi) .corruptData
  expectErr traces "xz.crossZstd" (.decompress .xz zHi) .corruptData
  expectErr traces "xz.hiPlusGzip" (.decompress .xz (xHi ++ gHi)) .corruptData
  expectErr traces "xz.hiPlusZstd" (.decompress .xz (xHi ++ zHi)) .corruptData
  let skip0 := mkZstdSkippable 0 "abc".toUTF8
  let skipF := mkZstdSkippable 15 ByteArray.empty
  expectOkEq traces "zstd.concat" (.decompress .zstd (zHi ++ zHi)) "hellohello".toUTF8
  expectOkEq traces "zstd.skipOnly" (.decompress .zstd skip0) ByteArray.empty
  expectOkEq traces "zstd.skipThenData" (.decompress .zstd (skip0 ++ zHi)) hi
  expectOkEq traces "zstd.dataThenSkip" (.decompress .zstd (zHi ++ skipF)) hi
  expectErr traces "zstd.truncSkip"
    (.decompress .zstd (skip0.extract 0 (skip0.size - 1))) .corruptData
  expectErr traces "zstd.trailingZero1" (.decompress .zstd (zHi ++ repByte 1 0)) .corruptData
  expectErr traces "zstd.trailingZero4" (.decompress .zstd (zHi ++ repByte 4 0)) .corruptData
  expectErr traces "zstd.crossGzip" (.decompress .zstd gHi) .corruptData
  expectErr traces "zstd.crossXz" (.decompress .zstd xHi) .corruptData
  expectErr traces "zstd.hiPlusGzip" (.decompress .zstd (zHi ++ gHi)) .corruptData
  expectErr traces "zstd.hiPlusXz" (.decompress .zstd (zHi ++ xHi)) .corruptData
  expectErr traces "zstd.skipPlusGzip" (.decompress .zstd (skip0 ++ gHi)) .corruptData
  let gBomb ← expectOk traces "bomb.gzip.mixedRef" (.compress .gzip (repByte (1024 * 1024) 0))
  expectErr traces "zstd.hiPlusGzipBomb"
    (.decompressWith .zstd { maxOutputBytes := some 64 } (zHi ++ gBomb)) .corruptData
  let zLong28Res ← runProgram "/usr/bin/zstd" "/bin/zstd"
    #["-c", "-q", "--no-progress", "--long=28"] hi
  assertTrue "zstd --long=28 failed" (zLong28Res.status == .exited 0)
  let zOver128 := ByteArray.mk #[0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x89, 0x01, 0x00, 0x00]
  let zOver128Fcs5 := ByteArray.mk #[
    0x28, 0xB5, 0x2F, 0xFD, 0x80, 0x89,
    0x05, 0x00, 0x00, 0x00,
    0x29, 0x00, 0x00,
    0x68, 0x65, 0x6C, 0x6C, 0x6F
  ]
  let zSingleSegOver128_4 := ByteArray.mk #[
    0x28, 0xB5, 0x2F, 0xFD, 0xA0,
    0x01, 0x00, 0x00, 0x08,
    0x01, 0x00, 0x00
  ]
  let zSingleSegOver128_8 := ByteArray.mk #[
    0x28, 0xB5, 0x2F, 0xFD, 0xE0,
    0x01, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00
  ]
  let zSingleSegHighBits8 := ByteArray.mk #[
    0x28, 0xB5, 0x2F, 0xFD, 0xE0,
    0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00
  ]
  let zWindow2GiBTwoBlock := ByteArray.mk #[
    0x28, 0xB5, 0x2F, 0xFD, 0x00, 0xA8,
    0x08, 0x00, 0x00, 0x41,
    0x09, 0x00, 0x00, 0x42
  ]
  let z8192 ← expectOk traces "ref.zstd.8192" (.compress .zstd (repByte 8192 0x42))
  expectOkEq traces "zstd.window128MiB"
    (.decompress .zstd (ByteArray.mk #[0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x88, 0x01, 0x00, 0x00]))
    ByteArray.empty
  expectErr traces "zstd.windowOver128MiB" (.decompress .zstd zOver128) .corruptData
  expectErr traces "zstd.windowOver128MiBFcs5" (.decompress .zstd zOver128Fcs5) .corruptData
  expectErr traces "zstd.singleSegOver128_4" (.decompress .zstd zSingleSegOver128_4) .corruptData
  expectErr traces "zstd.singleSegOver128_8" (.decompress .zstd zSingleSegOver128_8) .corruptData
  expectErr traces "zstd.singleSegHighBits8" (.decompress .zstd zSingleSegHighBits8) .corruptData
  expectErr traces "zstd.long28" (.decompress .zstd zLong28Res.stdout) .corruptData
  expectErr traces "zstd.window2GiBTwoBlock" (.decompress .zstd zWindow2GiBTwoBlock) .corruptData
  expectErr traces "zstd.8192PlusWindowOver128MiB"
    (.decompressWith .zstd { maxOutputBytes := some 64 } (z8192 ++ zOver128)) .corruptData
  expectErr traces "zstd.8192PlusSingleSegOver128_4"
    (.decompressWith .zstd { maxOutputBytes := some 64 } (z8192 ++ zSingleSegOver128_4)) .corruptData
  expectErr traces "zstd.8192PlusSingleSegOver128_8"
    (.decompressWith .zstd { maxOutputBytes := some 64 } (z8192 ++ zSingleSegOver128_8)) .corruptData
  expectErr traces "zstd.8192PlusSingleSegHighBits8"
    (.decompressWith .zstd { maxOutputBytes := some 64 } (z8192 ++ zSingleSegHighBits8)) .corruptData
  let xHiT1Res ← runProgram "/usr/bin/xz" "/bin/xz" #["-c", "-q", "-T1"] hi
  assertTrue "xz -c -q -T1 failed" (xHiT1Res.status == .exited 0 && 29 ≤ xHiT1Res.stdout.size)
  let xzTrunc29 := xHiT1Res.stdout.extract 0 29
  let gzTrunc13 := ByteArray.mk #[
    0x1F, 0x8B, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x73, 0x74, 0x1C
  ]
  let shortTruncTable ← batchDecode #[
    (codecTag .xz, capKey (some 1), xzTrunc29),
    (codecTag .xz, capKey none, xzTrunc29),
    (codecTag .gzip, capKey (some 1), gzTrunc13),
    (codecTag .gzip, capKey none, gzTrunc13)
  ]
  assertTrue "oracle must classify 29-byte truncated xz at cap=1 as corruptAfterLimit"
    (shortTruncTable.get? (codecTag .xz, capKey (some 1), xzTrunc29) == some .corruptAfterLimit)
  assertTrue "oracle must classify 29-byte truncated xz without cap as corrupt"
    (shortTruncTable.get? (codecTag .xz, capKey none, xzTrunc29) == some .corrupt)
  assertTrue "oracle must classify 13-byte truncated gzip at cap=1 as corruptAfterLimit"
    (shortTruncTable.get? (codecTag .gzip, capKey (some 1), gzTrunc13) == some .corruptAfterLimit)
  assertTrue "oracle must classify 13-byte truncated gzip without cap as corrupt"
    (shortTruncTable.get? (codecTag .gzip, capKey none, gzTrunc13) == some .corrupt)
  expectErr traces "xz.trunc29Cap1"
    (.decompressWith .xz { maxOutputBytes := some 1 } xzTrunc29) .corruptData
  expectErr traces "gzip.trunc13Cap1"
    (.decompressWith .gzip { maxOutputBytes := some 1 } gzTrunc13) .corruptData
  for i in [:pCount] do
    let plain := interopPayloads.getD i ByteArray.empty
    let pyGz := fixtures.getD (13 + i) ByteArray.empty
    let pyXz := fixtures.getD (13 + pCount + i) ByteArray.empty
    let pyZstd := fixtures.getD (13 + 2 * pCount + i) ByteArray.empty
    discard <| expectOk traces s!"interop.gzip.leanToPy.{i}" (.compress .gzip plain)
    discard <| expectOk traces s!"interop.xz.leanToPy.{i}" (.compress .xz plain)
    discard <| expectOk traces s!"interop.zstd.leanToPy.{i}" (.compress .zstd plain)
    expectOkEq traces s!"interop.gzip.pyToLean.{i}" (.decompress .gzip pyGz) plain
    expectOkEq traces s!"interop.xz.pyToLean.{i}" (.decompress .xz pyXz) plain
    expectOkEq traces s!"interop.zstd.pyToLean.{i}" (.decompress .zstd pyZstd) plain
  let pyGzConcat := fixtures.getD (13 + 2) ByteArray.empty ++ fixtures.getD (13 + 5) ByteArray.empty
  expectOkEq traces "interop.gzip.multiMember" (.decompress .gzip pyGzConcat) ("A".toUTF8 ++ rand37)
  let pyXzConcat :=
    fixtures.getD (13 + pCount + 2) ByteArray.empty ++
    repByte 4 0 ++
    fixtures.getD (13 + pCount + 5) ByteArray.empty
  expectOkEq traces "interop.xz.multiStream" (.decompress .xz pyXzConcat) ("A".toUTF8 ++ rand37)
  let pyZstdConcat :=
    fixtures.getD (13 + 2 * pCount + 2) ByteArray.empty ++
    fixtures.getD (13 + 2 * pCount + 5) ByteArray.empty
  expectOkEq traces "interop.zstd.multiFrame" (.decompress .zstd pyZstdConcat) ("A".toUTF8 ++ rand37)
  let mut corpus : Array (Array (ByteArray × ByteArray)) := #[#[], #[], #[]]
  let seedInputs : Array ByteArray := #[
    ByteArray.empty,
    hi,
    concatBytes (Array.replicate 24 "abcd".toUTF8),
    rand37
  ]
  for codec in allCodecs do
    let idx := (codecTag codec).toNat
    let mut entries : Array (ByteArray × ByteArray) := #[]
    for j in [:seedInputs.size] do
      let plain := seedInputs.getD j ByteArray.empty
      let comp ← expectOk traces s!"corpus.{codecName codec}.{j}" (.compress codec plain)
      entries := entries.push (plain, comp)
    corpus := corpus.setIfInBounds idx entries
  let wAfter ← snapshotWorld
  verifyTraces seed wBefore wAfter (← traces.get)
  pure (rng, corpus)

private def genPayload (rng : Rng) : ByteArray × Rng :=
  let (kind, rng) := rng.nextNat 5
  match kind with
  | 0 => (ByteArray.empty, rng)
  | 1 =>
    let (len, rng) := rng.nextRange 1 256
    (repByte len 0, rng)
  | 2 =>
    let (patLen, rng) := rng.nextRange 1 8
    let (pat, rng) := rng.nextBytes patLen
    let (reps, rng) := rng.nextRange 1 40
    (concatBytes (Array.replicate reps pat), rng)
  | 3 =>
    let (len, rng) := rng.nextRange 1 128
    rng.nextBytes len
  | _ =>
    let (len, rng) := rng.nextRange 129 512
    rng.nextBytes len

private def pickValidLevel (codec : Codec) (rng : Rng) : Option Nat × Rng :=
  let (useDefault, rng) := rng.nextBool
  if useDefault then
    (none, rng)
  else
    let (lo, hi) := match codec with
      | .zstd => (1, 5)
      | .xz => (0, 2)
      | .gzip => (1, 9)
    let (lv, rng) := rng.nextRange lo hi
    (some lv, rng)

private def pickValidThreads (codec : Codec) (rng : Rng) : Option Nat × Rng :=
  match codec with
  | .gzip => (none, rng)
  | .zstd | .xz => rng.choose #[none, some 0, some 1, some 2] none

private def pickCap (base : Nat) (rng : Rng) : Option Nat × Rng :=
  let (kind, rng) := rng.nextNat 5
  match kind with
  | 0 => (none, rng)
  | 1 => (some (max 1 base), rng)
  | 2 => (some (max 1 (base / 2)), rng)
  | 3 => (some (base + 64), rng)
  | _ => (some (64 * 1024), rng)

private def mutateStream (codec : Codec) (corpus : Array (Array (ByteArray × ByteArray)))
    (rng : Rng) : ByteArray × Rng :=
  let idx := (codecTag codec).toNat
  let entries := corpus.getD idx #[]
  let (_, comp) := entries.getD 0 (ByteArray.empty, ByteArray.empty)
  let ((_, chosen), rng) := rng.choose entries (ByteArray.empty, comp)
  let (kind, rng) := rng.nextNat 7
  match kind with
  | 0 =>
    let (cut, rng) := rng.nextNat (max 1 chosen.size)
    (chosen.extract 0 cut, rng)
  | 1 =>
    let (pos, rng) := rng.nextNat (max 1 chosen.size)
    let (bit, rng) := rng.nextNat 8
    (flipBit chosen pos bit, rng)
  | 2 =>
    let (tailLen, rng) := rng.nextRange 1 8
    let (tail, rng) := rng.nextBytes tailLen
    (chosen ++ tail ++ ByteArray.mk #[1], rng)
  | 3 =>
    let (zCount, rng) := rng.nextRange 1 5
    let (addNonZero, rng) := rng.nextBool
    let suffix := if addNonZero then repByte zCount 0 ++ ByteArray.mk #[0x42] else repByte zCount 0
    (chosen ++ suffix, rng)
  | 4 =>
    let (shift, rng) := rng.nextRange 1 2
    let otherEntries := corpus.getD ((idx + shift) % 3) #[]
    let ((_, other), rng) := rng.choose otherEntries (ByteArray.empty, ByteArray.empty)
    let (prependOwn, rng) := rng.nextBool
    (if prependOwn then chosen ++ other else other, rng)
  | 5 =>
    match codec with
    | .gzip =>
      let (legacyKind, rng) := rng.nextNat 3
      let payload := match legacyKind with
        | 0 => chosen ++ ByteArray.mk #[0x1F, 0x9D, 0x90, 0x61]
        | 1 => chosen ++ ByteArray.mk #[0] ++ chosen
        | _ => chosen ++ ByteArray.mk #[0x1F, 0x9E, 0x08] ++ chosen.extract 3 chosen.size
      (payload, rng)
    | .xz =>
      let (zCount, rng) := rng.nextRange 1 4
      (chosen ++ repByte zCount 0 ++ chosen, rng)
    | .zstd =>
      let (var, rng) := rng.nextNat 16
      let sk := mkZstdSkippable var.toUInt8 "sk".toUTF8
      let (trunc, rng) := rng.nextBool
      (if trunc then sk.extract 0 (sk.size - 1) else sk ++ chosen, rng)
  | _ =>
    let (len, rng) := rng.nextRange 0 64
    rng.nextBytes len

private def runRandomLoop (seed : UInt64) (steps : Nat) (rng0 : Rng)
    (corpus0 : Array (Array (ByteArray × ByteArray))) : IO Unit := do
  let wBefore ← snapshotWorld
  let traces ← IO.mkRef (#[] : Array TraceEntry)
  let mut rng := rng0
  let mut corpus := corpus0
  for i in [:steps] do
    let (codec, r1) := rng.choose allCodecs .zstd
    let (bucket, r2) := r1.nextNat 10
    rng := r2
    let idx := (codecTag codec).toNat
    let entries := corpus.getD idx #[]
    let fallback := entries.getD 0 (ByteArray.empty, ByteArray.empty)
    let label := s!"rand[{i}].{codecName codec}.b{bucket}"
    if bucket < 3 then
      let (plain, r3) := genPayload rng
      let (level, r4) := pickValidLevel codec r3
      let (threads, r5) := pickValidThreads codec r4
      let (noTimeout, r6) := r5.nextBool
      let (maxOut, r7) := pickCap (plain.size + 32) r6
      let (useDefault, r8) := r7.nextBool
      rng := r8
      let op := if useDefault then
        Op.compress codec plain
      else
        Op.compressWith codec {
          level
          threads
          timeoutMs := if noTimeout then none else some 30000
          maxInputBytes := some plain.size
          maxOutputBytes := maxOut
        } plain
      let out ← recordOp traces label op
      if let .ok comp := out then
        if entries.size < 40 && plain.size ≤ 512 then
          corpus := corpus.setIfInBounds idx (entries.push (plain, comp))
    else if bucket == 3 then
      let (plain, r3) := genPayload rng
      let (invKind, r4) := r3.nextNat 5
      let (badLv, r5) := r4.choose (invalidLevelValues codec) 99
      let (badTh, r6) := r5.choose (invalidThreadValues codec) 999999
      rng := r6
      let nonEmpty := if plain.isEmpty then "x".toUTF8 else plain
      let (opts, input) : CompressOptions × ByteArray := match invKind with
        | 0 => ({ timeoutMs := some 0 }, plain)
        | 1 => ({ maxOutputBytes := some 0 }, plain)
        | 2 => ({ maxInputBytes := some (nonEmpty.size - 1) }, nonEmpty)
        | 3 => ({ level := some badLv }, plain)
        | _ => ({ threads := some badTh }, plain)
      discard <| recordOp traces label (.compressWith codec opts input)
    else if bucket == 4 then
      let ((plain, comp), r3) := rng.choose entries fallback
      let (maxOut, r4) := pickCap plain.size r3
      let (noTimeout, r5) := r4.nextBool
      let (useDefault, r6) := r5.nextBool
      rng := r6
      let op := if useDefault then
        Op.decompress codec comp
      else
        Op.decompressWith codec {
          timeoutMs := if noTimeout then none else some 30000
          maxInputBytes := some comp.size
          maxOutputBytes := maxOut
        } comp
      discard <| recordOp traces label op
    else if bucket == 5 then
      let ((p1, c1), r3) := rng.choose entries fallback
      let ((p2, c2), r4) := r3.choose entries fallback
      let (withPad, r5) := r4.nextBool
      let (maxOut, r6) := pickCap (p1.size + p2.size) r5
      rng := r6
      let stream := if !withPad then
        c1 ++ c2
      else match codec with
        | .gzip => c1 ++ c2 ++ repByte 3 0
        | .xz => c1 ++ repByte 4 0 ++ c2 ++ repByte 4 0
        | .zstd => mkZstdSkippable 2 "pad".toUTF8 ++ c1 ++ c2
      discard <| recordOp traces label (.decompressWith codec { maxOutputBytes := maxOut } stream)
    else if bucket < 9 then
      let (mutated, r3) := mutateStream codec corpus rng
      let (useLooseCap, r4) := r3.nextBool
      let (smallCap, r5) := r4.nextRange 1 512
      rng := r5
      let maxOut := if useLooseCap then some (64 * 1024) else some smallCap
      discard <| recordOp traces label (.decompressWith codec { maxOutputBytes := maxOut } mutated)
    else
      let ((_, comp), r3) := rng.choose entries fallback
      let nonEmpty := if comp.isEmpty then "x".toUTF8 else comp
      let (invKind, r4) := r3.nextNat 3
      rng := r4
      let opts : DecompressOptions := match invKind with
        | 0 => { timeoutMs := some 0 }
        | 1 => { maxOutputBytes := some 0 }
        | _ => { maxInputBytes := some (nonEmpty.size - 1) }
      discard <| recordOp traces label (.decompressWith codec opts nonEmpty)
  let wAfter ← snapshotWorld
  verifyTraces seed wBefore wAfter (← traces.get)

private def cLocaleEnv : Array (String × Option String) :=
  #[("LC_ALL", some "C"), ("LANGUAGE", none)]

private def realPathOpt (path : System.FilePath) : IO (Option System.FilePath) := do
  try
    if ← path.pathExists then
      pure (some (← IO.FS.realPath path))
    else
      pure none
  catch _ =>
    pure none

private def runMount (mountBin : String) (args : Array String) : IO Unit := do
  let r ← IO.Process.output {
    cmd := mountBin
    args
    env := cLocaleEnv
  }
  assertTrue s!"{mountBin} {args} failed exit={r.exitCode}: {r.stderr}" (r.exitCode == 0)

private def bindCodecOverlay (codec : Codec) (replacementPath : String) : IO Unit := do
  let name := codecName codec
  let usrPath := s!"/usr/bin/{name}"
  let binPath := s!"/bin/{name}"
  let usrReal? ← realPathOpt usrPath
  let binReal? ← realPathOpt binPath
  if usrReal?.isSome then
    runMount "mount" #["--bind", replacementPath, usrPath]
  if let some binReal := binReal? then
    if usrReal? != some binReal then
      runMount "mount" #["--bind", replacementPath, binPath]

private def shadowBinDirWithoutCodecs (mountBin pythonBin : String)
    (origDir newDir targetDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll origDir
  IO.FS.createDirAll newDir
  runMount mountBin #["--bind", targetDir.toString, origDir.toString]
  let script :=
    "import os, sys\n" ++
    "orig = os.fsencode(sys.argv[1])\n" ++
    "dst = os.fsencode(sys.argv[2])\n" ++
    "skip = {b'gzip', b'xz', b'zstd'}\n" ++
    "for name in os.listdir(orig):\n" ++
    "    if name not in skip:\n" ++
    "        os.symlink(os.path.join(orig, name), os.path.join(dst, name))\n"
  let r ← IO.Process.output {
    cmd := pythonBin
    args := #["-c", script, origDir.toString, newDir.toString]
    env := cLocaleEnv
  }
  assertTrue s!"shadow symlink setup for {targetDir} failed exit={r.exitCode}: {r.stderr}"
    (r.exitCode == 0)
  runMount mountBin #["--bind", newDir.toString, targetDir.toString]

private def checkProbeStep (label : String) (env : Env) (op : Op)
    (expected : CompressError) (rejectWith? : Option Env := none) : IO Unit := do
  let w0 ← snapshotWorld
  let (elapsedNs, out) ← execOp op
  let w1 ← snapshotWorld
  assertTrue s!"{label}: expected error {repr expected}, got {fmtOutcome out}" (isErr out expected)
  assertTrue s!"{label}: leftover direct child process ({w1.procs.table.size})"
    (w1.procs.table.size == 1)
  assertTrue s!"{label}: model rejected {fmtOutcome out} (elapsedNs={elapsedNs})"
    (step env w0 w1 elapsedNs op out)
  if let some rejectEnv := rejectWith? then
    assertTrue s!"{label}: strict model unexpectedly accepted {fmtOutcome out}"
      (!step rejectEnv w0 w1 elapsedNs op out)

private def unavailableEnv : Env := {
  available := fun _ => false
  decode := fun _ _ _ => .corrupt
  decodeZstdBaseline := fun _ => .corrupt
  maxWorkNs := some 0
}

private def writeExecScript (path : System.FilePath) (body : String) : IO Unit := do
  IO.FS.writeFile path body
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }

/-- Entry point invoked by `leanswe-compress-probe` inside isolated mount namespaces. -/
def probeMain (args : List String) : IO UInt32 := do
  let hi := "hello".toUTF8
  let bad := "not-a-valid-header".toUTF8
  let legacyZ := ByteArray.mk #[0x1F, 0x9D, 0x90, 0x61]
  match args with
  | ["ping"] => pure 0
  | ["mask", blankPath] =>
    for codec in allCodecs do
      bindCodecOverlay codec blankPath
    for codec in allCodecs do
      let name := codecName codec
      checkProbeStep s!"ns.mask.{name}.comp" unavailableEnv (.compress codec hi) .toolNotFound
      checkProbeStep s!"ns.mask.{name}.compEmpty" unavailableEnv (.compress codec ByteArray.empty) .toolNotFound
      checkProbeStep s!"ns.mask.{name}.decompBad" unavailableEnv (.decompress codec bad) .toolNotFound
      checkProbeStep s!"ns.mask.{name}.decompLegacyZ" unavailableEnv (.decompress codec legacyZ) .toolNotFound
      checkProbeStep s!"ns.mask.{name}.compInvalidTimeout" unavailableEnv
        (.compressWith codec { timeoutMs := some 0 } hi) .invalidInput
      checkProbeStep s!"ns.mask.{name}.decompInvalidMaxOut" unavailableEnv
        (.decompressWith codec { maxOutputBytes := some 0 } bad) .invalidInput
      checkProbeStep s!"ns.mask.{name}.decompInvalidMaxIn" unavailableEnv
        (.decompressWith codec { maxInputBytes := some 2 } bad) .invalidInput
    pure 0
  | ["enoent", shadowRoot] =>
    let root : System.FilePath := shadowRoot
    let usrReal? ← realPathOpt "/usr/bin"
    let binReal? ← realPathOpt "/bin"
    runMount "mount" #["-t", "tmpfs", "tmpfs", root.toString]
    let origUsr := root / "orig_usr"
    shadowBinDirWithoutCodecs "mount" "/usr/bin/python3" origUsr (root / "new_usr") "/usr/bin"
    if let some binReal := binReal? then
      if usrReal? != some binReal then
        shadowBinDirWithoutCodecs (origUsr / "mount").toString (origUsr / "python3").toString
          (root / "orig_bin") (root / "new_bin") "/bin"
    for codec in allCodecs do
      let name := codecName codec
      for prog in #[s!"/usr/bin/{name}", s!"/bin/{name}"] do
        match ← LeanSwe.Io.Process.run { program := prog.toUTF8 } with
        | .error .notFound => pure ()
        | .error e =>
          throw (IO.userError s!"ns.enoent.{name}: expected ProcessError.notFound for {prog}, got error {repr e}")
        | .ok r =>
          throw (IO.userError s!"ns.enoent.{name}: expected ProcessError.notFound for {prog}, got ok {repr r.status}")
      checkProbeStep s!"ns.enoent.{name}.comp" unavailableEnv (.compress codec hi) .toolNotFound
      checkProbeStep s!"ns.enoent.{name}.decomp" unavailableEnv (.decompress codec bad) .toolNotFound
    pure 0
  | ["timeout", sleepScript, validGzipPath] =>
    let validGzip ← IO.FS.readBinFile validGzipPath
    bindCodecOverlay .gzip sleepScript
    let timeoutEnv : Env := {
      available := fun _ => true
      decode := fun _ _ _ => .corrupt
      decodeZstdBaseline := fun _ => .corrupt
      maxWorkNs := some 2_000_000_000
    }
    checkProbeStep "ns.timeout.gzip.comp" timeoutEnv
      (.compressWith .gzip { timeoutMs := some 25 } hi) .timedOut
    checkProbeStep "ns.timeout.gzip.decompValid" timeoutEnv
      (.decompressWith .gzip { timeoutMs := some 25 } validGzip) .timedOut
    checkProbeStep "ns.timeout.gzip.decompInvalid" timeoutEnv
      (.decompressWith .gzip { timeoutMs := some 25 } bad) .timedOut
    pure 0
  | ["cmdfail", exit127Script, exit126Script, oomScript, memLimitScript, threadPoolScript, validGzipPath, validXzPath, validZstdPath] =>
    let validGzip ← IO.FS.readBinFile validGzipPath
    let validXz ← IO.FS.readBinFile validXzPath
    let validZstd ← IO.FS.readBinFile validZstdPath
    let envFail : Env := {
      available := fun _ => true
      decode := fun _ _ _ => .ok hi
      decodeZstdBaseline := fun _ => .ok hi
      hostFailure := true
    }
    let envStrict : Env := { envFail with hostFailure := false }
    bindCodecOverlay .gzip exit127Script
    bindCodecOverlay .xz exit126Script
    bindCodecOverlay .zstd memLimitScript
    checkProbeStep "ns.cmdfail.gzip.exit127" envFail (.decompress .gzip validGzip) .commandFailed (some envStrict)
    checkProbeStep "ns.cmdfail.xz.exit126" envFail (.decompress .xz validXz) .commandFailed (some envStrict)
    checkProbeStep "ns.cmdfail.zstd.memLimit" envFail (.decompress .zstd validZstd) .commandFailed (some envStrict)
    bindCodecOverlay .zstd threadPoolScript
    checkProbeStep "ns.cmdfail.zstd.threadPool" envFail (.decompress .zstd validZstd) .commandFailed (some envStrict)
    bindCodecOverlay .gzip oomScript
    checkProbeStep "ns.cmdfail.gzip.oom" envFail (.decompress .gzip validGzip) .commandFailed (some envStrict)
    pure 0
  | _ => throw (IO.userError s!"unexpected compress probe args: {repr args}")

private def parseBoolEnv (name : String) : IO (Option Bool) := do
  match ← IO.getEnv name with
  | none | some "" => pure none
  | some "0" => pure (some false)
  | some "1" => pure (some true)
  | some v => throw (IO.userError s!"invalid {name} value: {v}")

private def requireNsFlag : IO Bool := do
  match ← parseBoolEnv "LEANSWE_COMPRESS_REQUIRE_NS" with
  | some v => pure v
  | none => return (← parseBoolEnv "LEANSWE_FS_REQUIRE_NS").getD false

private def fmtProcOut (out : IO.Process.Output) : String :=
  let parts := [out.stderr.trimAscii.toString, out.stdout.trimAscii.toString].filter (!·.isEmpty)
  if parts.isEmpty then "(no output)" else " ".intercalate parts

private def runNsSubprobe (label probe : String) (nsFlags subArgs : Array String) : IO Unit := do
  let r ← IO.Process.output {
    cmd := "unshare"
    args := nsFlags ++ #["--", probe] ++ subArgs
    env := cLocaleEnv
  }
  assertTrue s!"compress ns {label} probe failed exit={r.exitCode}: {fmtProcOut r}"
    (r.exitCode == 0)

private def compressFixtureOrThrow (codec : Codec) (input : ByteArray) : IO ByteArray := do
  match ← compress codec input with
  | .ok bs => pure bs
  | .error e => throw (IO.userError s!"failed to build {codecName codec} probe fixture: {repr e}")

private def runNsMaskProbe : IO Unit := do
  let requireNs ← requireNsFlag
  let probe := ((← IO.appDir) / "leanswe-compress-probe").toString
  let selfPing ← IO.Process.output { cmd := probe, args := #["ping"] }
  assertTrue s!"compress probe ping failed exit={selfPing.exitCode}: {fmtProcOut selfPing}"
    (selfPing.exitCode == 0)
  let nsFlags := #["-rm", "--propagation", "private"]
  let ping? ← try
    pure (some (← IO.Process.output {
      cmd := "unshare"
      args := nsFlags ++ #["--", probe, "ping"]
      env := cLocaleEnv
    }))
  catch
    | .noFileOrDirectory .. => pure none
    | e => throw e
  match ping? with
  | none =>
    if requireNs then
      throw (IO.userError "compress ns mask probe required but skipped: unshare not found")
    IO.eprintln "compress ns mask probe skipped: unshare not found"
  | some pingOut =>
    if pingOut.exitCode != 0 then
      let reason := s!"unshare exit={pingOut.exitCode}: {fmtProcOut pingOut}"
      if requireNs then
        throw (IO.userError s!"compress ns mask probe required but skipped: {reason}")
      IO.eprintln s!"compress ns mask probe skipped: {reason}"
    else
      let hi := "hello".toUTF8
      let validGzip ← compressFixtureOrThrow .gzip hi
      let validXz ← compressFixtureOrThrow .xz hi
      let validZstd ← compressFixtureOrThrow .zstd hi
      let tmpDir ← IO.FS.createTempDir
      let blank := tmpDir / "blank"
      let shadowRoot := tmpDir / "shadow"
      let sleepScript := tmpDir / "sleep.sh"
      let exit127Script := tmpDir / "exit127.sh"
      let exit126Script := tmpDir / "exit126.sh"
      let oomScript := tmpDir / "oom.sh"
      let memLimitScript := tmpDir / "memlimit.sh"
      let threadPoolScript := tmpDir / "threadpool.sh"
      let gzPath := tmpDir / "valid.gz"
      let xzPath := tmpDir / "valid.xz"
      let zstPath := tmpDir / "valid.zst"
      try
        IO.FS.writeBinFile blank ByteArray.empty
        IO.setAccessRights blank {}
        IO.FS.createDirAll shadowRoot
        writeExecScript sleepScript "#!/bin/sh\nexec /bin/sleep 2\n"
        writeExecScript exit127Script "#!/bin/sh\nexit 127\n"
        writeExecScript exit126Script "#!/bin/sh\nexit 126\n"
        writeExecScript oomScript "#!/bin/sh\necho \"/usr/bin/gzip: memory_exhausted\" >&2\nexit 1\n"
        writeExecScript memLimitScript "#!/bin/sh\nprintf '%s\\n' '/*stdin*\\ : Decoding error (36) : Allocation error : not enough memory ' >&2\nexit 1\n"
        writeExecScript threadPoolScript "#!/bin/sh\nprintf '%s\\n' 'zstd: error 104 : Failed creating I/O thread pool ' >&2\nexit 104\n"
        IO.FS.writeBinFile gzPath validGzip
        IO.FS.writeBinFile xzPath validXz
        IO.FS.writeBinFile zstPath validZstd
        runNsSubprobe "mask" probe nsFlags #["mask", blank.toString]
        runNsSubprobe "enoent" probe nsFlags #["enoent", shadowRoot.toString]
        runNsSubprobe "timeout" probe nsFlags #["timeout", sleepScript.toString, gzPath.toString]
        runNsSubprobe "cmdfail" probe nsFlags #[
          "cmdfail",
          exit127Script.toString,
          exit126Script.toString,
          oomScript.toString,
          memLimitScript.toString,
          threadPoolScript.toString,
          gzPath.toString,
          xzPath.toString,
          zstPath.toString
        ]
      finally
        try IO.FS.removeDirAll tmpDir catch _ => pure ()

private def runSuite (seed : UInt64) (steps : Nat) : IO Unit := do
  let (rng, corpus) ← runDirectedChecks seed (Rng.seed seed)
  runRandomLoop seed steps rng corpus
  runNsMaskProbe

/-- Registered fuzz suite definition for `LeanSwe.Io.Compress`. -/
def suite : FuzzSuite := { name := "compress", run := runSuite }

end Fuzz.Compress
