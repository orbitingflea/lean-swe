import Fuzz.EnvVars.Suite

/-- Child executable invoked via `execve(2)` by `Fuzz.EnvVars.suite`. -/
def main (args : List String) : IO Unit :=
  Fuzz.EnvVars.probeMain args
