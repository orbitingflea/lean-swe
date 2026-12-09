import Fuzz.Fs.Suite

def main (args : List String) : IO UInt32 :=
  Fuzz.Fs.probeMain args
