namespace Fuzz.Common

structure FuzzSuite where
  name : String
  run : (seed : UInt64) → (steps : Nat) → IO Unit

def readSysctl (name : String) (maxVal : UInt8) : IO UInt8 := do
  let path := s!"/proc/sys/fs/{name}"
  let raw ← try IO.FS.readFile path catch e =>
    throw (IO.userError s!"cannot read {path}: {e}")
  let trimmed := raw.trimAscii.toString
  let val? : Option UInt8 := match trimmed with
    | "0" => some 0
    | "1" => some 1
    | "2" => if maxVal >= 2 then some 2 else none
    | _ => none
  match val? with
  | some v => pure v
  | none => throw (IO.userError s!"unexpected value in {path}: {repr trimmed}")

end Fuzz.Common
