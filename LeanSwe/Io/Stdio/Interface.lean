/-!
Unbuffered Linux byte-stream I/O over raw descriptors `0`, `1`, and `2`. Flush Lean's buffered
`IO.print` and `IO.eprint` before mixing them with `writeStdout` or `writeStderr`. Do not mix
buffered `IO.getStdin` reads with raw `readStdin` on descriptor `0`. Record-oriented sockets such
as `SOCK_SEQPACKET` and non-canonical `VMIN=0` terminal polling are out of scope.

Calls retry `EINTR` internally. On inherited `O_NONBLOCK` descriptors, calls wait with `poll(2)`
and back off up to a cap on repeated `EAGAIN`. Under Lean `4.37`, descriptors `0`, `1`, and `2`
closed at launch are remapped to `/dev/null` before user code runs. Unusable streams throw
`IO.Error`, including wrong-direction descriptors, directory input, broken-pipe writes, and reset
sockets. Clean EOF on `readStdin` returns an empty `ByteArray`. On a Linux PTY master whose slave
side is closed, writes that fit in the kernel PTY buffer succeed immediately without waiting. Once
the PTY buffer is full, writes wait instead of throwing `IO.Error`. They block, or back off on
`EAGAIN` under `O_NONBLOCK`, until a slave reopens and drains enough buffer space.
-/

namespace LeanSwe.Io.Stdio

@[extern "leanswe_stdio_read_stdin"]
private opaque rawReadStdin (maxBytes : @& Nat) : IO ByteArray

@[extern "leanswe_stdio_write_fd"]
private opaque rawWriteFd (isStderr : Bool) (bytes : @& ByteArray) : IO Unit

/--
Read up to `maxBytes` bytes from descriptor `0`. Passing `0` returns an empty `ByteArray`
immediately without reading. On a clean EOF, such as a closed pipe write end or a TCP `FIN`,
`readStdin` with `maxBytes > 0` returns an empty `ByteArray` instead of throwing `IO.Error`.
-/
def readStdin (maxBytes : Nat) : IO ByteArray := rawReadStdin maxBytes

/--
Write all `bytes` to descriptor `1`. Empty input is a no-op. Each call blocks and drains
thread-local `SIGPIPE` without changing process-wide signal handlers. On a Linux PTY master whose
slave side is closed, writes that fit in the kernel PTY buffer succeed immediately without
waiting. Once the PTY buffer is full, `writeStdout` waits instead of throwing `IO.Error`. It
blocks, or backs off on `EAGAIN` when `O_NONBLOCK` is set, until a slave reopens and drains enough
buffer space. If a write fails partway through, a prefix of `bytes` may already have been written.
-/
def writeStdout (bytes : ByteArray) : IO Unit := rawWriteFd false bytes

/-- Same contract as `writeStdout`, targeting descriptor `2`. -/
def writeStderr (bytes : ByteArray) : IO Unit := rawWriteFd true bytes

end LeanSwe.Io.Stdio
