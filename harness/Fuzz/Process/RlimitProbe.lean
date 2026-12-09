import Fuzz.Process.Suite

@[extern "leanswe_fuzz_process_start_epipe_trap"]
private opaque rawStartEpipeTrap : IO Unit

@[extern "leanswe_fuzz_process_stop_epipe_trap"]
private opaque rawStopEpipeTrap : IO UInt32

def main (args : List String) : IO UInt32 :=
  Fuzz.Process.rlimitProbeMain rawStartEpipeTrap rawStopEpipeTrap args
