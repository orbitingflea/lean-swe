import Fuzz.TempDir.Suite

def main (args : List String) : IO Unit :=
  Fuzz.TempDir.probeMain args
