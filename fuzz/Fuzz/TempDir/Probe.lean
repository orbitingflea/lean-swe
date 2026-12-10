import Fuzz.TempDir.Suite

def main (args : List String) : IO UInt32 :=
  Fuzz.TempDir.probeMain args
