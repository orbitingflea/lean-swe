import Fuzz.Stdio.Suite

/-- Child executable invoked via `execv(2)` by `Fuzz.Stdio.suite`. -/
def main (args : List String) : IO UInt32 :=
  Fuzz.Stdio.probeMain args
