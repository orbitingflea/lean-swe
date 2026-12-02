namespace Fuzz.Common

/-- Minimal descriptor for a real-execution fuzz suite. -/
structure FuzzSuite where
  /-- Suite key matching `harness/Fuzz/suites.json` and `--suite <name>`. -/
  name : String
  /-- Run `steps` seeded fuzz steps, throwing on any model mismatch. -/
  run : (seed : UInt64) → (steps : Nat) → IO Unit

end Fuzz.Common
