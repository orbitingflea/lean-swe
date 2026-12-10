import Fuzz.Clock.Suite
import Fuzz.Common.Runner
import Fuzz.Common.Suite
import Fuzz.Compress.Suite
import Fuzz.EnvVars.Suite
import Fuzz.Fs.Suite
import Fuzz.Git.Suite
import Fuzz.Process.Suite
import Fuzz.ProcessSandbox.Suite
import Fuzz.Random.Suite
import Fuzz.SlotPool.Suite
import Fuzz.Stdio.Suite
import Fuzz.TempDir.Suite

open Fuzz.Common

private def suites : List FuzzSuite :=
  [Fuzz.Clock.suite, Fuzz.Compress.suite, Fuzz.EnvVars.suite, Fuzz.Fs.suite, Fuzz.Git.suite,
    Fuzz.Process.suite, Fuzz.ProcessSandbox.suite, Fuzz.Random.suite, Fuzz.SlotPool.suite,
    Fuzz.Stdio.suite, Fuzz.TempDir.suite]

def main (args : List String) : IO UInt32 := runWithSuites suites args
