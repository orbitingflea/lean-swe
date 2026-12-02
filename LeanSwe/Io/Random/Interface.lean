/-! Linux OS entropy interface backed by `getrandom(2)`. -/

namespace LeanSwe.Io.Random

@[extern "leanswe_random_bytes"]
private opaque randomBytesRaw (n : @& Nat) : IO ByteArray

/--
Read `n` bytes from the Linux kernel entropy pool via `getrandom(2)`, retrying `EINTR` and
short reads until all `n` bytes are filled.

Returns an `IO.Error` on `getrandom(2)` failure or when `n` exceeds the platform's representable
scalar or array size (`ENOMEM`). Like other Lean `ByteArray` allocations, host out-of-memory
inside the Lean allocator aborts the process.
-/
def randomBytes (n : Nat) : IO ByteArray :=
  randomBytesRaw n

end LeanSwe.Io.Random
