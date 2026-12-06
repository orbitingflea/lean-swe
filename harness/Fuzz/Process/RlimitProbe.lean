import Fuzz.Process.Suite

def main (args : List String) : IO UInt32 :=
  Fuzz.Process.rlimitProbeMain args
