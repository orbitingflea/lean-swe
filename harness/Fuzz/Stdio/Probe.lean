import Fuzz.Stdio.Suite

def main (args : List String) : IO UInt32 :=
  Fuzz.Stdio.probeMain args
