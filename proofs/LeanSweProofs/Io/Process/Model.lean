import LeanSwe.Io.Process.Types
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.World

namespace LeanSweProofs.Io.Process.Model

open LeanSwe.Io.Process LeanSweProofs.World LeanSweProofs.Io

private abbrev FsError := LeanSwe.Io.Fs.FsError

def validateAbsPath (p : ByteArray) : Bool :=
  Fs.Model.validateAbsPath p

def validateArg (a : ByteArray) : Bool :=
  !a.data.contains 0

def validateEnvPair (kv : ByteArray × ByteArray) : Bool :=
  isValidEnvKey kv.1 && !kv.2.data.contains 0

def validateSpec (spec : RunSpec) : Bool :=
  validateAbsPath spec.program &&
    spec.args.all validateArg &&
    spec.cwd.all validateAbsPath &&
    spec.env.all (·.all validateEnvPair)

private def mapEq {κ α : Type} [BEq κ] [Hashable κ] (eq : α → α → Bool)
    (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va =>
      acc && match b.get? k with
        | some vb => eq va vb
        | none => false

private def setEq {α : Type} [BEq α] [Hashable α] (a b : Std.HashSet α) : Bool :=
  a.size == b.size && a.fold (init := true) fun acc x => acc && b.contains x

private def lockEq : LockState → LockState → Bool
  | .unlocked, .unlocked => true
  | .shared a, .shared b => setEq a b
  | .exclusive a, .exclusive b => a == b
  | _, _ => false

private def fsEq (a b : FsState) : Bool :=
  mapEq (· == ·) a.nodes b.nodes && mapEq lockEq a.locks b.locks

private def worldEq (w w' : World) : Bool :=
  fsEq w.fs w'.fs && w.procs.self == w'.procs.self && mapEq (· == ·) w.procs.table w'.procs.table

structure ExecMeta where
  fs : Fs.Model.HostMeta := {}
  pageSize : Nat := 4096
  rlimStack : Option Nat := some 8388608
  timeoutSlackNs : Nat := 10_000_000_000
  deriving Inhabited

def ExecMeta.isValid (w : World) (em : ExecMeta) : Bool :=
  em.fs.isValid w && (em.pageSize == 4096 || em.pageSize == 16384 || em.pageSize == 65536)

def validSignal (sig : UInt32) : Bool :=
  1 <= sig && sig <= 64

def validExitStatus : ExitStatus → Bool
  | .exited _ => true
  | .signaled sig => validSignal sig

structure ExecCall where
  fs : FsState
  host : ExecMeta
  resolvedProgram : AbsPath
  programData : ByteArray
  childCwd : AbsPath
  argv0 : ByteArray
  args : Array ByteArray
  env : Array EnvEntry
  stdin : ByteArray
  procs : ProcsState
  childPid : Pid
  childPgid : Pid
  deriving Inhabited

inductive ExecPlan where
  | loadErr (allowed : List ProcessError)
  | exec (accept : RunResult → World → Bool)
      (mayLoadErr : List ProcessError := [])
      (acceptTooLarge : Nat → World → Bool := fun _ _ => false)
      (acceptTimedOut : World → Bool := fun _ => false)
      (maxWorkNs : Option Nat → Option Nat := fun _ => some 0)
      (minOkNs : RunResult → Nat := fun _ => 0)

instance : Inhabited ExecPlan := ⟨.exec fun _ _ => false⟩

def ExecPlan.exact (res : RunResult) (maxWorkNs : Option Nat := some 0)
    (minOkNs : Nat := 0) : ExecPlan :=
  .exec (fun r _ => r == res) [] (fun cap _ => res.stdout.size + res.stderr.size > cap)
    (fun _ => true) (fun _ => maxWorkNs) (fun _ => minOkNs)

abbrev ChildOracle := ExecCall → ExecPlan

def effectiveEnv (self : Proc) (spec : RunSpec) : Array EnvEntry :=
  match spec.env with
  | none => self.env
  | some pairs => pairs.map fun (k, v) => ⟨k, v⟩

private def pushErr (xs : List ProcessError) (e : ProcessError) : List ProcessError :=
  if xs.contains e then xs else xs ++ [e]

private def mergeErrs (a b : List ProcessError) : List ProcessError :=
  b.foldl pushErr a

private def mapFsErr? : FsError → Option ProcessError
  | .invalidInput => some .invalidInput
  | .notFound => some .notFound
  | .permissionDenied => some .permissionDenied
  | .notDir => some .notDir
  | .symlinkLoop => some .symlinkLoop
  | _ => none

private def mapFsErrs (es : List FsError) : List ProcessError :=
  es.foldl (init := []) fun acc e =>
    match mapFsErr? e with
    | some pe => pushErr acc pe
    | none => acc

private def failWith (must : List FsError) (may : List ProcessError) : List ProcessError :=
  mergeErrs (mapFsErrs must) may

private def mayProtErrs (mp : Bool) : List ProcessError :=
  if mp then [.permissionDenied] else []

private inductive ResolveFollowRes where
  | ok (target : AbsPath) (trail : Bool) (may : List ProcessError)
  | fail (allowed : List ProcessError)

private def resolveFollow (w : World) (m : Fs.Model.HostMeta) (raw : ByteArray) :
    ResolveFollowRes :=
  match Fs.Model.parseCanonical? raw with
  | none => .fail [.invalidInput]
  | some p =>
    match Fs.Model.resolvePath w m p .followFinal with
    | .err errs _ mp => .fail (failWith errs (mayProtErrs mp))
    | .missing _ _ _ mp => .fail (failWith [.notFound] (mayProtErrs mp))
    | .found target trail mp => .ok target trail (mayProtErrs mp)

def mayBeTooBig (em : ExecMeta) (spec : RunSpec) (effEnv : Array EnvEntry) : Bool :=
  let progNul := spec.program.size + 1
  let (maxArg, argBytes) := spec.args.foldl (init := (progNul, 0)) fun (m, s) a =>
    let n := a.size + 1
    (max m n, s + n)
  let (maxStr, envBytes) := effEnv.foldl (init := (maxArg, 0)) fun (m, s) e =>
    let n := e.key.size + e.value.size + 2
    (max m n, s + n)
  let count := 1 + spec.args.size + effEnv.size
  let stackBytes := progNul + argBytes + envBytes + 4128 + 64
  let (argLimit, stackOk) : Nat × Bool := match em.rlimStack with
    | none => (6291456, true)
    | some r =>
      (max (min (r / 4) 6291456) 131072,
       stackBytes <= max em.pageSize (r - r % em.pageSize))
  maxStr > 32 * em.pageSize || stackBytes + count * 8 + em.pageSize > argLimit || !stackOk

/-- Relational step predicate for `run`. Spawns the direct child with a fresh caller-namespace
`childPid > 1` and isolated process group `childPgid = childPid`. Both `w.procs.table` and
`w'.procs.table` model every non-reaped process (thread group) in the caller's PID namespace:
`zombie = false` while at least one thread in the process has not finished exiting, and
`zombie = true` once the entire thread group has terminated awaiting reaping by its parent. Reaped
processes are absent from `table`.

On `.ok`, `.error .outputTooLarge`, and executable `.error .timedOut`,
`!w'.procs.table.contains childPid` enforces that the direct child is both terminated and reaped.
`elapsedNs` is an optional `CLOCK_MONOTONIC` span in nanoseconds bracketing `run`. Whenever
`spec.timeoutMs = some ms` (with `deadlineNs = ms.toNat * 1_000_000`), `elapsedNs` is required
(failing closed on `none`) and every branch enforces `elapsedNs <= deadlineNs + em.timeoutSlackNs`.
When `spec.timeoutMs = none`, `.error .timedOut` is always rejected and `elapsedNs` is unchecked
except when an executable `.ok r` outcome has `minOkNs r > 0`. On `.ok r`, `ExecPlan.exec.minOkNs`
(type `RunResult → Nat`, defaulting to `fun _ => 0`) requires `elapsedNs.any (· >= minOkNs r)`
whenever `minOkNs r > 0`, failing closed on `none` regardless of `spec.timeoutMs`. When
`spec.timeoutMs = some ms` and `deadlineNs + em.timeoutSlackNs < minOkNs r`, no `elapsedNs` accepts
`.ok r`. Whenever `maxWorkNs cap? = some workNs`, oracles must ensure that every reachable `.ok r`
outcome satisfies `minOkNs r <= workNs`.
Pre-validation errors never return `.error .timedOut`. Post-validation pre-exec errors (including
`.loadErr`) preserve `worldEq w w'`, keeping `childPid` absent, and accept `.error .timedOut` only
when `spec.timeoutMs = some ms`, `ms.toNat * 1_000_000 <= em.timeoutSlackNs`, and
`elapsedNs.any (· >= ms.toNat * 1_000_000)`. On `.ok`, surviving descendants in `PGID = childPid`
remain permitted and are governed by `accept`. On `.error .outputTooLarge` and executable
`.error .timedOut`, `!w'.procs.hasLivePgid childPid` enforces that no live process remains in
`PGID = childPid`, while permitting already-terminated zombie descendants (`zombie = true`)
awaiting reaping, whether held by a parent that escaped `PGID = childPid` or reparented to PID `1`
or a subreaper before reaping. Executable `.error .timedOut` additionally requires
`maxWorkNs (spec.maxOutputBytes.map UInt64.toNat)` to be `none` or `some workNs` with
`deadlineNs <= workNs + em.timeoutSlackNs`, `elapsedNs.any (· >= deadlineNs)`,
`World.externalStep w w'`, and `acceptTimedOut w'`. `ExecPlan.exec.maxWorkNs` defaults to
`fun _ => some 0` (fail closed); return `none` for children with unbounded work. Because a timeout
can fire before the child mutates external state (including before `execve(2)` completes),
executable `acceptTimedOut` must allow unchanged `w`.

`call.procs.table` inserts `childPid` with `stdin := { unread := spec.stdin, eof := true }` and
default open empty `stdout` and `stderr`, leaving caller streams unchanged. On `.ok`, a connector
delivers `spec.stdin` sequentially once to the shared standard input stream on descriptor `0` of the
direct child. If either a descendant that inherits descriptor `0` or another holder of the shared
read end consumes bytes from that stream, the connector does not deliver those bytes again to the
direct child. While the direct child has not exited, delivery continues across temporary read pauses
until either the connector delivers all bytes of `spec.stdin` to that stream or every holder of the
shared read end closes it. Once the connector delivers all bytes of `spec.stdin` to that stream,
including when `spec.stdin` is empty, the connector signals EOF. After the direct child exits with
undelivered bytes remaining, the connector may continue delivering until either it delivers all
bytes to that stream or every holder closes the shared read end. The connector may instead stop
sending undelivered bytes and signal EOF by closing the write end. An `.ok` `accept` predicate must
tolerate EOF at any delivered prefix for any surviving holder once the direct child exits. When no
descendant or other holder consumes from that stream, the direct child observes `spec.stdin` through
EOF under pure `Stdio.Model.step` reads while its own `stdin` stays open before it exits. On
`.error .timedOut` or `.error .outputTooLarge`, a connector may close child standard streams before
termination. `acceptTimedOut` and `acceptTooLarge` must tolerate both premature `stdin` EOF at any
written prefix and closed `stdout` and `stderr`.

Boundary assumptions:
1. Caller `pgid` stability (`World.externalStep` and `step`): no concurrent mutation of the
   caller's own process group (`setpgid(2)` or `setsid(2)` in-process, or pre-exec parent
   `setpgid(2)`) occurs during the modeled step.
2. Single PID namespace: parent and child execute in the caller's PID namespace (no pending
   `unshare(CLONE_NEWPID)` or `setns(2)` before `run`), so every forked child has caller-namespace
   `childPid > 1`. `isFreshGroup` reserves both live and zombie PIDs and PGIDs in `w.procs.table`.
3. No post-`waitpid` reuse or external group join (`.ok`, `.error .outputTooLarge`, and
   `.error .timedOut`): no external process is assigned PID or PGID `childPid` after `waitpid(2)`
   returns before `w'` is observed, and no task outside `PGID = childPid` (unrelated or descendant,
   first-time or rejoining) moves into `PGID = childPid` via `setpgid(2)` or `setsid(2)` while any
   live, dying, or zombie task holds that group. `isFreshGroup` reserves both live and zombie PIDs
   and PGIDs.
4. Permitted `SIGKILL` and settled teardown (`.error .outputTooLarge` and `.error .timedOut`): no
   child or descendant holds credentials (including setuid-root, peer non-root setuid executables,
   file capabilities, or saved-set-UID switches) or host/LSM/seccomp/ptrace policy rejecting the
   caller's `SIGKILL`, and `w'.procs.table` is observed after `SIGKILL`-queued tasks finish
   termination (becoming reaped or `zombie = true`, excluding tasks hung indefinitely in
   uninterruptible sleep on host faults).
5. Bounded host overhead and timer slack: whenever `spec.timeoutMs = some ms`
   (`deadlineNs = ms.toNat * 1_000_000`), both bounds hold within `em.timeoutSlackNs` nanoseconds:
   (a) Deadline response (all outcomes, including `maxWorkNs = none`, `workNs > deadlineNs`, and
   pre-validation errors): total elapsed time satisfies `elapsedNs <= deadlineNs + em.timeoutSlackNs`.
   (b) Completion progress (pre-exec errors, `.loadErr`, and `.exec` calls where `maxWorkNs`
   returns `some workNs`): total overhead beyond `0` (pre-exec/`.loadErr`) or `workNs` is at most
   `em.timeoutSlackNs`, so calls with `deadlineNs > workNs + em.timeoutSlackNs` finish before the
   deadline and do not return `.error .timedOut`.
   Overhead encompasses specification validation, argument, environment, and `stdin` allocation and
   copying (including alternative implementations that copy `spec.stdin`), pipe and descriptor
   setup/duplication/closing, `fork(2)`/`chdir(2)`/`execve(2)`, `pidfd_open(2)`, signal-mask and
   pending-signal operations, external monotonic clock bracketing, kernel timer slack and
   coalescing (`PR_SET_TIMERSLACK`, `ppoll(2)` accuracy estimation, and inherited child timer
   slack), scheduling preemption, in-loop pipe reads/writes and `EINTR` retries, output buffer
   growth, post-deadline pipe draining, post-loop buffer copy-out and deallocation,
   `SIGKILL`+`waitpid(2)` teardown, and bounded child setup, polling (such as reparent waits), and
   I/O absorbed into `workNs = 0` by the oracle. Intentionally unmodeled: `.ok r` latency strictly
   between `minOkNs r` and `deadlineNs + em.timeoutSlackNs` (or at or above `minOkNs r` when
   `spec.timeoutMs = none`), non-timeout `.error` latency (below `deadlineNs + em.timeoutSlackNs`
   when `spec.timeoutMs = some ms`, or arbitrary when `spec.timeoutMs = none`), and partial
   side-effect milestone timing when `workNs > deadlineNs`.
6. Monotonic clock lower bounds (`.ok r` with `minOkNs r > 0`): `CLOCK_MONOTONIC` is non-decreasing
   across the bracketed `run` call, host monotonic uptime stays below `2^62` nanoseconds (matching
   `LeanSweProofs.Io.Clock.sleepNanosLimit`), and oracles encoding relative `nanosleep(2)` lower
   bounds cap mandatory sleep at `2^62` nanoseconds to stay sound under Linux `ktime_t` clamping at
   `KTIME_MAX = 2^63 - 1` nanoseconds. -/
def step (oracle : ChildOracle) (w : World) (em : ExecMeta) (spec : RunSpec)
    (out : Except ProcessError RunResult) (w' : World)
    (childPid : Pid := w.procs.nextFreshPid) (elapsedNs : Option Nat := none) : Bool :=
  let withinDeadline : Bool :=
    match spec.timeoutMs with
    | none => true
    | some ms => elapsedNs.any (· <= ms.toNat * 1000000 + em.timeoutSlackNs)
  let timedOutAllowed (maxWorkNs : Option Nat) : Bool :=
    match spec.timeoutMs with
    | none => false
    | some ms =>
      let deadlineNs := ms.toNat * 1000000
      maxWorkNs.all (deadlineNs <= · + em.timeoutSlackNs) &&
        elapsedNs.any (· >= deadlineNs)
  let acceptErr (allowed : List ProcessError) (allowTimeout : Bool := false) : Bool :=
    worldEq w w' && match out with
      | .error .timedOut => allowTimeout && timedOutAllowed (some 0)
      | .error e => e != .outputTooLarge && allowed.contains e
      | .ok _ => false
  if !w.isValid || !w'.isValid || !em.isValid w || !w.procs.isFreshGroup childPid ||
      !withinDeadline then false
  else match w.procs.selfProc? with
    | none => false
    | some self =>
      if !validateSpec spec then
        acceptErr [.invalidInput]
      else
        let chdirRes : Except (List ProcessError) (AbsPath × Bool × List ProcessError) :=
          match spec.cwd with
          | none => .ok (self.cwd, em.fs.deadCwds.contains w.procs.self, [])
          | some raw =>
            match resolveFollow w em.fs raw with
            | .fail allowed => .error allowed
            | .ok target _ may =>
              match Fs.Model.expectDir w em.fs target with
              | .err e => .error (failWith [e] may)
              | .ok _ => .ok (target, false, may)
        match chdirRes with
        | .error allowed => acceptErr allowed true
        | .ok (childCwd, childDeadCwd, may1) =>
          let effEnv := effectiveEnv self spec
          let bigMay : List ProcessError :=
            if mayBeTooBig em spec effEnv then [.invalidInput] else []
          match resolveFollow w em.fs spec.program with
          | .fail allowed => acceptErr (mergeErrs (mergeErrs allowed may1) bigMay) true
          | .ok target trail may2 =>
            let mayExec := mergeErrs (mergeErrs may1 may2) bigMay
            let failProg (es : List FsError) : Bool :=
              acceptErr (failWith es mayExec) true
            match w.fs.nodes.get? target with
            | some (.file data mode) =>
              if trail then failProg [.notDir]
              else
                let denied :=
                  if Fs.Model.isPrivileged em.fs then (mode &&& 0o111) == 0
                  else Fs.Model.permDenied em.fs target mode 1
                if denied then failProg [.permissionDenied]
                else if data.isEmpty then
                  acceptErr (pushErr mayExec .notExecutable) true
                else
                  let childDeadCwds :=
                    if childDeadCwd then em.fs.deadCwds.insert childPid else em.fs.deadCwds
                  let childProc : Proc :=
                    { cwd := childCwd, env := effEnv, pgid := childPid,
                      stdin := { unread := spec.stdin, eof := true } }
                  let call : ExecCall := {
                    fs := w.fs
                    host := { em with fs := { em.fs with deadCwds := childDeadCwds } }
                    resolvedProgram := target
                    programData := data
                    childCwd
                    argv0 := spec.program
                    args := spec.args
                    env := effEnv
                    stdin := spec.stdin
                    procs := { w.procs with table := w.procs.table.insert childPid childProc }
                    childPid
                    childPgid := childPid
                  }
                  match oracle call with
                  | .loadErr allowed => acceptErr (mergeErrs allowed mayExec) true
                  | .exec accept mayLoad acceptTooLarge acceptTimedOut maxWorkNs minOkNs =>
                    match out with
                    | .error .outputTooLarge =>
                      match spec.maxOutputBytes with
                      | none => false
                      | some cap =>
                        !w'.procs.table.contains childPid && !w'.procs.hasLivePgid childPid &&
                          World.externalStep w w' && acceptTooLarge cap.toNat w'
                    | .error .timedOut =>
                      timedOutAllowed (maxWorkNs (spec.maxOutputBytes.map UInt64.toNat)) &&
                        !w'.procs.table.contains childPid && !w'.procs.hasLivePgid childPid &&
                        World.externalStep w w' && acceptTimedOut w'
                    | .error _ => acceptErr (mergeErrs mayExec mayLoad)
                    | .ok r =>
                      let withinCap := match spec.maxOutputBytes with
                        | none => true
                        | some cap => r.stdout.size + r.stderr.size <= cap.toNat
                      let minNs := minOkNs r
                      let metMinOk := minNs == 0 || elapsedNs.any (· >= minNs)
                      withinCap && validExitStatus r.status && metMinOk &&
                        !w'.procs.table.contains childPid &&
                        World.externalStep w w' && accept r w'
            | some (.dir _) => failProg [.permissionDenied]
            | some (.symlink _) => failProg [.symlinkLoop]
            | none =>
              failProg [if em.fs.others.contains target then
                (if trail then .notDir else .permissionDenied) else .notFound]

end LeanSweProofs.Io.Process.Model
