import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Compress.Interface
import LeanSwe.Io.Process.Interface
import LeanSweProofs.Io.Compress.Model
import Std.Data.HashMap.Basic

/-!
Differential fuzz suite and isolated mount-namespace masking probe for `LeanSwe.Io.Compress`.
-/

namespace Fuzz.Compress

open Fuzz.Common
open LeanSwe.Io.Compress
open LeanSwe.Io.Process
open LeanSweProofs.Io.Compress.Model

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

private def pyDecodeScript : String :=
  "import lzma, os, struct, subprocess, sys, threading, zlib\n" ++
  "UNBOUNDED = (1 << 64) - 1\n" ++
  "MAX_ORACLE = 2 * 1024 * 1024\n" ++
  "zstd_bin = '/usr/bin/zstd' if os.path.exists('/usr/bin/zstd') else '/bin/zstd'\n" ++
  "def fail_kind(out_len, cap):\n" ++
  "    return (3 if cap is not None and out_len > cap else 2, b'')\n" ++
  "def zstd_prefix(data):\n" ++
  "    n = len(data)\n" ++
  "    if n == 0:\n" ++
  "        return (False, b'')\n" ++
  "    pos = 0\n" ++
  "    while pos < n:\n" ++
  "        if pos + 4 <= n and data[pos:pos + 4] == b'\\x28\\xb5\\x2f\\xfd':\n" ++
  "            if pos + 9 > n:\n" ++
  "                return (False, data[:pos])\n" ++
  "            fhd = data[pos + 4]\n" ++
  "            if fhd & 0x08:\n" ++
  "                return (False, data[:pos])\n" ++
  "            fcs_flag = fhd >> 6\n" ++
  "            single = (fhd & 0x20) != 0\n" ++
  "            has_ck = (fhd & 0x04) != 0\n" ++
  "            did_flag = fhd & 0x03\n" ++
  "            wnd = 0 if single else 1\n" ++
  "            did = (0, 1, 2, 4)[did_flag]\n" ++
  "            fcs = (1 if single else 0, 2, 4, 8)[fcs_flag]\n" ++
  "            cur = pos + 5 + wnd + did + fcs\n" ++
  "            if cur > n:\n" ++
  "                return (False, data[:pos])\n" ++
  "            while True:\n" ++
  "                if cur + 3 > n:\n" ++
  "                    return (False, data)\n" ++
  "                bh = data[cur] | (data[cur + 1] << 8) | (data[cur + 2] << 16)\n" ++
  "                last = bh & 1\n" ++
  "                btype = (bh >> 1) & 3\n" ++
  "                bsize = bh >> 3\n" ++
  "                if btype == 3:\n" ++
  "                    return (False, data[:cur])\n" ++
  "                payload = 1 if btype == 1 else bsize\n" ++
  "                cur += 3 + payload\n" ++
  "                if cur > n:\n" ++
  "                    return (False, data)\n" ++
  "                if last:\n" ++
  "                    break\n" ++
  "            if has_ck:\n" ++
  "                cur += 4\n" ++
  "                if cur > n:\n" ++
  "                    return (False, data)\n" ++
  "            pos = cur\n" ++
  "        elif pos + 8 <= n and 0x50 <= data[pos] <= 0x5F and data[pos + 1:pos + 4] == b'\\x2a\\x4d\\x18':\n" ++
  "            fsize = struct.unpack_from('<I', data, pos + 4)[0]\n" ++
  "            if pos + 8 + fsize > n:\n" ++
  "                return (False, data[:pos])\n" ++
  "            pos += 8 + fsize\n" ++
  "        else:\n" ++
  "            return (False, data[:pos])\n" ++
  "    return (True, data)\n" ++
  "def step_limit(out_len, cap):\n" ++
  "    if cap is not None and out_len <= cap and cap < MAX_ORACLE:\n" ++
  "        return cap + 1 - out_len\n" ++
  "    return MAX_ORACLE + 1 - out_len\n" ++
  "def dec_gzip(data, cap):\n" ++
  "    n = len(data)\n" ++
  "    if n == 0:\n" ++
  "        return (2, b'')\n" ++
  "    pos = 0\n" ++
  "    out = bytearray()\n" ++
  "    while pos < n:\n" ++
  "        if pos > 0 and data[pos] == 0:\n" ++
  "            if all(b == 0 for b in data[pos:]):\n" ++
  "                break\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        if n - pos < 20 or data[pos:pos + 3] != b'\\x1f\\x8b\\x08' or (data[pos + 3] & 0xE0) != 0:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        d = zlib.decompressobj(16 + zlib.MAX_WBITS)\n" ++
  "        chunk_in = data[pos:]\n" ++
  "        try:\n" ++
  "            while True:\n" ++
  "                if len(out) >= MAX_ORACLE + 1:\n" ++
  "                    if cap is not None and len(out) > cap:\n" ++
  "                        return (1, b'')\n" ++
  "                    raise RuntimeError('gzip oracle size limit exceeded')\n" ++
  "                out.extend(d.decompress(chunk_in, step_limit(len(out), cap)))\n" ++
  "                if not d.unconsumed_tail:\n" ++
  "                    break\n" ++
  "                chunk_in = d.unconsumed_tail\n" ++
  "            out.extend(d.flush())\n" ++
  "        except zlib.error:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        if not d.eof:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        pos = n - len(d.unused_data)\n" ++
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
  "        d = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)\n" ++
  "        chunk_in = data[pos:]\n" ++
  "        try:\n" ++
  "            while True:\n" ++
  "                if len(out) >= MAX_ORACLE + 1:\n" ++
  "                    if cap is not None and len(out) > cap:\n" ++
  "                        return (1, b'')\n" ++
  "                    raise RuntimeError('xz oracle size limit exceeded')\n" ++
  "                out.extend(d.decompress(chunk_in, max_length=step_limit(len(out), cap)))\n" ++
  "                if d.eof or d.needs_input:\n" ++
  "                    break\n" ++
  "                chunk_in = b''\n" ++
  "        except lzma.LZMAError:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        if not d.eof:\n" ++
  "            return fail_kind(len(out), cap)\n" ++
  "        pos = n - len(d.unused_data)\n" ++
  "    if cap is not None and len(out) > cap:\n" ++
  "        return (1, b'')\n" ++
  "    return (0, bytes(out))\n" ++
  "def dec_zstd(data, cap):\n" ++
  "    frames_ok, prefix = zstd_prefix(data)\n" ++
  "    if not frames_ok and not prefix:\n" ++
  "        return (2, b'')\n" ++
  "    p = subprocess.Popen(\n" ++
  "        [zstd_bin, '-d', '-c', '-q', '--no-progress'],\n" ++
  "        stdin=subprocess.PIPE,\n" ++
  "        stdout=subprocess.PIPE,\n" ++
  "        stderr=subprocess.DEVNULL,\n" ++
  "        env={'LC_ALL': 'C'},\n" ++
  "    )\n" ++
  "    def feed():\n" ++
  "        try:\n" ++
  "            p.stdin.write(prefix)\n" ++
  "        except OSError:\n" ++
  "            pass\n" ++
  "        finally:\n" ++
  "            try:\n" ++
  "                p.stdin.close()\n" ++
  "            except OSError:\n" ++
  "                pass\n" ++
  "    t = threading.Thread(target=feed, daemon=True)\n" ++
  "    t.start()\n" ++
  "    out = bytearray()\n" ++
  "    capped = False\n" ++
  "    try:\n" ++
  "        limit = MAX_ORACLE + 1\n" ++
  "        while len(out) < limit:\n" ++
  "            chunk = p.stdout.read(min(65536, limit - len(out)))\n" ++
  "            if not chunk:\n" ++
  "                break\n" ++
  "            out.extend(chunk)\n" ++
  "        if len(out) >= limit:\n" ++
  "            capped = True\n" ++
  "            p.terminate()\n" ++
  "    finally:\n" ++
  "        p.stdout.close()\n" ++
  "        try:\n" ++
  "            rc = p.wait(timeout=5)\n" ++
  "        except subprocess.TimeoutExpired:\n" ++
  "            p.kill()\n" ++
  "            rc = p.wait()\n" ++
  "        t.join(timeout=5)\n" ++
  "    if capped:\n" ++
  "        if cap is not None and len(out) > cap:\n" ++
  "            return (1 if frames_ok else 3, b'')\n" ++
  "        raise RuntimeError('zstd oracle size limit exceeded')\n" ++
  "    if not frames_ok or rc != 0:\n" ++
  "        return fail_kind(len(out), cap)\n" ++
  "    if cap is not None and len(out) > cap:\n" ++
  "        return (1, b'')\n" ++
  "    return (0, bytes(out))\n" ++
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
  "import io, lzma, struct, sys, zipfile, zlib\n" ++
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
  "raw = sys.stdin.buffer.read()\n" ++
  "n = struct.unpack_from('>I', raw, 0)[0]\n" ++
  "off = 4\n" ++
  "payloads = []\n" ++
  "for _ in range(n):\n" ++
  "    sz = struct.unpack_from('>I', raw, off)[0]\n" ++
  "    off += 4\n" ++
  "    payloads.append(raw[off:off + sz])\n" ++
  "    off += sz\n" ++
  "items = [full_hdr, bytes(bad_hcrc), stored, dyn_src, dyn, raw_zlib, pkzip, bytes(res_flg), legacy_lzma]\n" ++
  "for p in payloads:\n" ++
  "    items.append(mk_gzip(p, 0))\n" ++
  "for p in payloads:\n" ++
  "    items.append(lzma.compress(p, format=lzma.FORMAT_XZ))\n" ++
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

private def verifyTraces (seed : UInt64) (traces : Array TraceEntry) : IO Unit := do
  let mut seen : Std.HashMap DecodeKey Unit := {}
  let mut unique : Array DecodeKey := #[]
  for tr in traces do
    if let some key := opDecodeQuery? tr.op tr.out then
      if !seen.contains key then
        seen := seen.insert key ()
        unique := unique.push key
  let table ← batchDecode unique
  let env : Env := {
    available := fun _ => true
    decode := fun c cap bs => table.getD (codecTag c, capKey cap, bs) .corrupt
    maxWorkNs := some normalMaxWorkNs
  }
  for tr in traces do
    if !step env tr.elapsedNs tr.op tr.out then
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
    expectErr traces s!"bomb.{name}.decomp"
      (.decompressWith codec { maxOutputBytes := some 64 } bombComp) .outputTooLarge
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
  assertTrue "unexpected fixture count" (fixtures.size == 9 + 2 * pCount)
  let gzipFullHdr := fixtures.getD 0 ByteArray.empty
  let gzipBadHcrc := fixtures.getD 1 ByteArray.empty
  let gzipStored := fixtures.getD 2 ByteArray.empty
  let gzipDynSrc := fixtures.getD 3 ByteArray.empty
  let gzipDyn := fixtures.getD 4 ByteArray.empty
  let rawZlib := fixtures.getD 5 ByteArray.empty
  let pkzip := fixtures.getD 6 ByteArray.empty
  let gzipReservedFlg := fixtures.getD 7 ByteArray.empty
  let legacyLzma := fixtures.getD 8 ByteArray.empty
  expectOkEq traces "gzip.fullHdr" (.decompress .gzip gzipFullHdr) "hello header".toUTF8
  expectErr traces "gzip.badHcrc" (.decompress .gzip gzipBadHcrc) .corruptData
  expectOkEq traces "gzip.stored" (.decompress .gzip gzipStored) "stored block payload".toUTF8
  expectOkEq traces "gzip.dyn" (.decompress .gzip gzipDyn) gzipDynSrc
  expectErr traces "gzip.reservedFlg" (.decompress .gzip gzipReservedFlg) .corruptData
  expectOkEq traces "gzip.concat" (.decompress .gzip (gHi ++ gHi)) "hellohello".toUTF8
  expectOkEq traces "gzip.trailingZero1" (.decompress .gzip (gHi ++ repByte 1 0)) hi
  expectOkEq traces "gzip.trailingZero5" (.decompress .gzip (gHi ++ repByte 5 0)) hi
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
  for i in [:pCount] do
    let plain := interopPayloads.getD i ByteArray.empty
    let pyGz := fixtures.getD (9 + i) ByteArray.empty
    let pyXz := fixtures.getD (9 + pCount + i) ByteArray.empty
    discard <| expectOk traces s!"interop.gzip.leanToPy.{i}" (.compress .gzip plain)
    discard <| expectOk traces s!"interop.xz.leanToPy.{i}" (.compress .xz plain)
    expectOkEq traces s!"interop.gzip.pyToLean.{i}" (.decompress .gzip pyGz) plain
    expectOkEq traces s!"interop.xz.pyToLean.{i}" (.decompress .xz pyXz) plain
  let pyGzConcat := fixtures.getD (9 + 2) ByteArray.empty ++ fixtures.getD (9 + 5) ByteArray.empty
  expectOkEq traces "interop.gzip.multiMember" (.decompress .gzip pyGzConcat) ("A".toUTF8 ++ rand37)
  let pyXzConcat :=
    fixtures.getD (9 + pCount + 2) ByteArray.empty ++
    repByte 4 0 ++
    fixtures.getD (9 + pCount + 5) ByteArray.empty
  expectOkEq traces "interop.xz.multiStream" (.decompress .xz pyXzConcat) ("A".toUTF8 ++ rand37)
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
  verifyTraces seed (← traces.get)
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
  verifyTraces seed (← traces.get)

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

private def bindMask (blankPath target : String) : IO Unit := do
  let r ← IO.Process.output {
    cmd := "mount"
    args := #["--bind", blankPath, target]
    env := cLocaleEnv
  }
  assertTrue s!"mount --bind {blankPath} {target} failed exit={r.exitCode}: {r.stderr}"
    (r.exitCode == 0)

private def checkUnavailable (label : String) (op : Op) (expected : CompressError) : IO Unit := do
  let env : Env := {
    available := fun _ => false
    decode := fun _ _ _ => .corrupt
    maxWorkNs := some normalMaxWorkNs
  }
  let (elapsedNs, out) ← execOp op
  assertTrue s!"{label}: expected error {repr expected}, got {fmtOutcome out}" (isErr out expected)
  assertTrue s!"{label}: model rejected {fmtOutcome out} (elapsedNs={elapsedNs})"
    (step env elapsedNs op out)

/-- Entry point invoked by `leanswe-compress-probe` inside an isolated mount namespace. -/
def probeMain (args : List String) : IO UInt32 := do
  match args with
  | ["ping"] => pure 0
  | ["mask", blankPath] =>
    for codec in allCodecs do
      let name := codecName codec
      let usrPath := s!"/usr/bin/{name}"
      let binPath := s!"/bin/{name}"
      let usrReal? ← realPathOpt usrPath
      let binReal? ← realPathOpt binPath
      if usrReal?.isSome then
        bindMask blankPath usrPath
      if let some binReal := binReal? then
        if usrReal? != some binReal then
          bindMask blankPath binPath
    let hi := "hello".toUTF8
    let bad := "not-a-valid-header".toUTF8
    let legacyZ := ByteArray.mk #[0x1F, 0x9D, 0x90, 0x61]
    for codec in allCodecs do
      let name := codecName codec
      checkUnavailable s!"ns.{name}.comp" (.compress codec hi) .toolNotFound
      checkUnavailable s!"ns.{name}.compEmpty" (.compress codec ByteArray.empty) .toolNotFound
      checkUnavailable s!"ns.{name}.decompBad" (.decompress codec bad) .toolNotFound
      checkUnavailable s!"ns.{name}.decompLegacyZ" (.decompress codec legacyZ) .toolNotFound
      checkUnavailable s!"ns.{name}.compInvalidTimeout"
        (.compressWith codec { timeoutMs := some 0 } hi) .invalidInput
      checkUnavailable s!"ns.{name}.decompInvalidMaxOut"
        (.decompressWith codec { maxOutputBytes := some 0 } bad) .invalidInput
      checkUnavailable s!"ns.{name}.decompInvalidMaxIn"
        (.decompressWith codec { maxInputBytes := some 2 } bad) .invalidInput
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
      let tmpDir ← IO.FS.createTempDir
      let blank := tmpDir / "blank"
      try
        IO.FS.writeBinFile blank ByteArray.empty
        IO.setAccessRights blank {}
        let r ← IO.Process.output {
          cmd := "unshare"
          args := nsFlags ++ #["--", probe, "mask", blank.toString]
          env := cLocaleEnv
        }
        assertTrue s!"compress ns mask probe failed exit={r.exitCode}: {fmtProcOut r}"
          (r.exitCode == 0)
      finally
        try IO.FS.removeFile blank catch _ => pure ()
        try IO.FS.removeDir tmpDir catch _ => pure ()

private def runSuite (seed : UInt64) (steps : Nat) : IO Unit := do
  let (rng, corpus) ← runDirectedChecks seed (Rng.seed seed)
  runRandomLoop seed steps rng corpus
  runNsMaskProbe

/-- Registered fuzz suite definition for `LeanSwe.Io.Compress`. -/
def suite : FuzzSuite := { name := "compress", run := runSuite }

end Fuzz.Compress
