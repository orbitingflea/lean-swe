/-!
Unbuffered Linux byte-stream I/O over raw descriptors `0`, `1`, and `2`. Flush Lean's buffered
`IO.print` and `IO.eprint` before mixing them with `writeStdout` or `writeStderr`. Do not mix
buffered `IO.getStdin` reads with raw `readStdin` on descriptor `0`. Record-oriented sockets such
as `SOCK_SEQPACKET` and non-canonical `VMIN=0` terminal polling are out of scope.

Calls retry `EINTR` internally. On inherited `O_NONBLOCK` descriptors, calls wait with `poll(2)`
and back off up to a cap on repeated `EAGAIN`. Under Lean `4.37`, descriptors `0`, `1`, and `2`
closed at launch are remapped to `/dev/null` before user code runs. Unusable or peer-closed
streams return `.error .closed` (`EBADF`, `EISDIR`, `EPIPE`, `ECONNRESET`, `ENOTCONN`, `ESHUTDOWN`,
and `EIO` on a PTY master or hung-up character device) and latch per descriptor for subsequent
non-zero reads and non-empty writes. Fatal host faults (`ENOMEM`, `ENOSPC`, `EFAULT`, disk `EIO`,
`poll(2)` or `pthread_sigmask(3)` failures, and unexpected `0`-byte or oversized returns) throw
`IO.Error`. Clean EOF on `readStdin` returns `.ok ByteArray.empty`.

On a Linux PTY master whose slave side is closed, writes that fit in the kernel PTY buffer succeed
immediately without waiting. Once the PTY buffer is full, writes wait instead of returning
`.error .closed` or throwing `IO.Error`. They block, or back off on `EAGAIN` under `O_NONBLOCK`,
until a slave reopens and drains enough buffer space.

Two POSIX `SIGPIPE` caveats apply to non-empty writes. Pre-blocked process-directed pending
`SIGPIPE` skips draining because `sigpending(2)` returns the union of thread-directed and
process-directed sets. `S_ISFIFO` matches both anonymous pipes and named FIFOs, so any partial
write (`put < chunk`) on either without `EPIPE` (including `O_NONBLOCK` or signal-interrupted
partial writes) triggers `sigtimedwait(2)`, as does an `fstat(2)` failure after a partial write.
-/

namespace LeanSwe.Io.Stdio

/-- Typed error for unusable or peer-closed standard streams. -/
inductive StdioError where
  | closed
  deriving BEq, DecidableEq, Repr, Inhabited

@[extern "leanswe_stdio_read_stdin"]
private opaque rawReadStdin (maxBytes : @& Nat) : IO (Except StdioError ByteArray)

@[extern "leanswe_stdio_write_fd"]
private opaque rawWriteFd (isStderr : Bool) (bytes : @& ByteArray) : IO (Except StdioError Unit)

/--
Read up to `maxBytes` bytes from descriptor `0`. Passing `0` returns `.ok ByteArray.empty`
immediately without reading, even after `.error .closed`. On a clean EOF, such as a closed pipe
write end or a TCP `FIN`, `readStdin` with `maxBytes > 0` returns `.ok ByteArray.empty`.
-/
def readStdin (maxBytes : Nat) : IO (Except StdioError ByteArray) := rawReadStdin maxBytes

/--
Write all `bytes` to descriptor `1`. Empty input returns `.ok ()` without writing or changing the
`SIGPIPE` mask, even after `.error .closed`. Non-empty calls block and drain thread-local `SIGPIPE`
without changing process-wide signal handlers. See the module comment for `SIGPIPE` caveats and
Linux PTY master closed-slave behavior. If a write fails partway through, a prefix of `bytes` may
already have been written.
-/
def writeStdout (bytes : ByteArray) : IO (Except StdioError Unit) := rawWriteFd false bytes

/-- Same contract as `writeStdout`, targeting descriptor `2`. -/
def writeStderr (bytes : ByteArray) : IO (Except StdioError Unit) := rawWriteFd true bytes

end LeanSwe.Io.Stdio
