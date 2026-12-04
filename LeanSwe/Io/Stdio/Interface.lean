/-!
Unbuffered Linux standard I/O over raw descriptors `0` (`stdin`), `1` (`stdout`), and `2`
(`stderr`). Flush Lean's buffered `IO.getStdin`/`IO.print`/`IO.eprint` before mixing. `EINTR` is
retried internally, inherited `O_NONBLOCK` descriptors are waited with `poll(2)` until ready, and
writes block and drain thread-local `SIGPIPE` per call without changing process-wide signal
handlers. Under Lean `4.37`, descriptors closed at process launch are mapped to `/dev/null` before
user code runs. Any closed or unusable stream (disconnected peer, wrong-direction descriptor,
directory input, or reset socket) throws an `IO.Error`.
-/

namespace LeanSwe.Io.Stdio

@[extern "leanswe_stdio_read_stdin"]
private opaque rawReadStdin (maxBytes : @& Nat) : IO ByteArray

@[extern "leanswe_stdio_write_fd"]
private opaque rawWriteFd (isStderr : Bool) (bytes : @& ByteArray) : IO Unit

/-- Read up to `maxBytes` bytes from `fd 0` (`0` returns empty immediately); throws if closed. -/
def readStdin (maxBytes : Nat) : IO ByteArray := rawReadStdin maxBytes

/--
Write all `bytes` to `fd 1` (empty is a no-op); suppresses `SIGPIPE` and throws if closed/broken
(a prefix of `bytes` may already have been written).
-/
def writeStdout (bytes : ByteArray) : IO Unit := rawWriteFd false bytes

/-- Same contract as `writeStdout`, targeting `fd 2` (`stderr`). -/
def writeStderr (bytes : ByteArray) : IO Unit := rawWriteFd true bytes

end LeanSwe.Io.Stdio
