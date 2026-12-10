import Fuzz.Compress.Suite

def main (args : List String) : IO UInt32 :=
  Fuzz.Compress.probeMain args
