namespace Fuzz.Common

@[extern "leanswe_fuzz_sig_start"]
private opaque rawSigStart (periodNanos : UInt64) (rawGetrandom : Bool) : IO Unit

@[extern "leanswe_fuzz_sig_stop"]
private opaque rawSigStop : IO UInt32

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
