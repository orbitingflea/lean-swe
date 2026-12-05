/-! Shared `SIGALRM` (`SA_RESTART` off) interrupt generator for harness `EINTR` tests. -/

namespace Fuzz.Common

@[extern "leanswe_fuzz_sig_start"]
private opaque rawSigStart (periodNanos : UInt64) (rawGetrandom : Bool) : IO Unit

@[extern "leanswe_fuzz_sig_stop"]
private opaque rawSigStop : IO UInt32

/--
Run `act` while delivering `SIGALRM` (`SA_RESTART` off) to the calling thread every `periodNanos`
nanoseconds. Set `rawGetrandom := true` to route `getrandom(2)` directly to `SYS_getrandom` during
`act` so glibc 2.41+ vDSO userspace generation does not mask real kernel short reads.
-/
def withSigalrm {α : Type} (periodNanos : UInt64) (act : IO α) (rawGetrandom : Bool := false) :
    IO (α × UInt32) := do
  rawSigStart periodNanos rawGetrandom
  try
    let res ← act
    let hits ← rawSigStop
    pure (res, hits)
  catch e =>
    try discard rawSigStop catch _ => pure ()
    throw e

end Fuzz.Common
