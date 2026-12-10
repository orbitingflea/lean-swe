import Fuzz.ProcessSandbox.Suite

def main (args : List String) : IO UInt32 :=
  Fuzz.ProcessSandbox.probeMain args
