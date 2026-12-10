import Fuzz.Git.Suite

def main (args : List String) : IO UInt32 :=
  Fuzz.Git.probeMain args
