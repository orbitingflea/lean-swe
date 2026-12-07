namespace Fuzz.Common

@[extern "leanswe_fuzz_sig_start"]
private opaque rawSigStart (periodNanos : UInt64) (rawGetrandom : Bool) : IO Unit

@[extern "leanswe_fuzz_sig_stop"]
private opaque rawSigStop : IO UInt32

@[extern "leanswe_fuzz_sig_start_eintr"]
private opaque rawSigStartEintr (count : UInt32) : IO Unit

@[extern "leanswe_fuzz_sig_stop_eintr"]
private opaque rawSigStopEintr : IO UInt32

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

def withGetrandomEintr {α : Type} (count : UInt32) (act : IO α) : IO (α × UInt32) := do
  rawSigStartEintr count
  try
    let res ← act
    let rem ← rawSigStopEintr
    pure (res, count - rem)
  catch e =>
    try discard rawSigStopEintr catch _ => pure ()
    throw e

end Fuzz.Common
