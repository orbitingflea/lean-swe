import Fuzz.EnvVars.Suite

def main (args : List String) : IO Unit :=
  Fuzz.EnvVars.probeMain args
