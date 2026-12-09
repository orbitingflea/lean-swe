namespace Fuzz.Common

structure FuzzSuite where
  name : String
  run : (seed : UInt64) → (steps : Nat) → IO Unit

end Fuzz.Common
