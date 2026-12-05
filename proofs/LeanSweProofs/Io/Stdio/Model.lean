import LeanSweProofs.World

/-!
Logical behavior model for `LeanSwe.Io.Stdio` (`readStdin`, `writeStdout`, `writeStderr`) over
`LeanSweProofs.World.Procs`.
- `readStdin n`: empty no-op when `n = 0`; `.closed` iff `stdin.closed`; otherwise pops a non-empty
  prefix (`<= n`) from `stdin.unread`, or returns empty at EOF once `stdin.unread` is empty.
- `writeStdout` / `writeStderr`: no-op when empty; `.closed` with `0` bytes appended when already
  closed; appends all `bytes` when open (`midClosePrefix? = none`); or appends `bytes[0..k)`
  (`k < bytes.size`) and marks `closed := true` with `.closed` on mid-write peer close
  (`midClosePrefix? = some k`). Peer closure after all bytes land is `.written` + `externalStep`.
Inherited `O_NONBLOCK` descriptors are waited and retried internally so callers see normal waiting
streams. Under Lean `4.37`, detached launch streams (`0`, `1`, `2` closed at spawn) map to
`/dev/null` (immediate EOF on read; writes succeed and discard bytes). `stdout.written` and
`stderr.written` are per-channel emission logs (exact byte sequences sent to channels `1` and `2`,
even when both share a terminal or merged stream). The single `.closed` outcome covers any closed
or unusable stream (disconnected peer, wrong-direction descriptor, directory input, reset socket);
fatal host faults (`ENOMEM`, `ENOSPC`, `EIO`, `EFAULT`) stay outside this model.
-/

namespace LeanSweProofs.Io.Stdio.Model

open LeanSweProofs.World

/-- Callable operations on `LeanSwe.Io.Stdio`. -/
inductive Op where
  | readStdin (maxBytes : Nat) | writeStdout (bytes : ByteArray) | writeStderr (bytes : ByteArray)
  deriving BEq, DecidableEq

/-- Logical outcome of one `Stdio` call, abstracting away OS-specific error encodings. -/
inductive Outcome where
  | read (bytes : ByteArray) | written | closed
  deriving BEq, DecidableEq

/-- Validate one `readStdin maxBytes` transition on `stdin`. -/
def stepRead (s : InStream) (maxBytes : Nat) (out : Outcome) : Option InStream :=
  if maxBytes == 0 then if out == .read ByteArray.empty then some s else none
  else if s.closed then if out == .closed then some s else none
  else match out with
    | .read bs =>
      if s.unread.isEmpty then if s.eof && bs.isEmpty then some s else none
      else if 0 < bs.size && bs.size <= maxBytes && bs.size <= s.unread.size &&
          s.unread.extract 0 bs.size == bs then
        some { s with unread := s.unread.extract bs.size s.unread.size }
      else none
    | _ => none

/-- Validate one `writeStdout` or `writeStderr` transition on an output stream. -/
def stepWrite (s : OutStream) (bytes : ByteArray) (out : Outcome)
    (midClosePrefix? : Option Nat := none) : Option OutStream :=
  if bytes.isEmpty then if out == .written && midClosePrefix?.isNone then some s else none
  else if s.closed then if out == .closed && midClosePrefix?.isNone then some s else none
  else match out, midClosePrefix? with
    | .written, none => some { s with written := s.written ++ bytes }
    | .closed, some k =>
      if k < bytes.size then some { written := s.written ++ bytes.extract 0 k, closed := true }
      else none
    | _, _ => none

/-- Validate one `Stdio` transition from `w`, updating only `self`'s matching stream. -/
def step (w : World) (op : Op) (out : Outcome)
    (midClosePrefix? : Option Nat := none) : Option World := do
  guard w.isValid
  let p ← w.procs.selfProc?
  let p' ← match op with
    | .readStdin n =>
      guard midClosePrefix?.isNone
      pure { p with stdin := ← stepRead p.stdin n out }
    | .writeStdout bs => pure { p with stdout := ← stepWrite p.stdout bs out midClosePrefix? }
    | .writeStderr bs => pure { p with stderr := ← stepWrite p.stderr bs out midClosePrefix? }
  some { w with procs := { w.procs with table := w.procs.table.insert w.procs.self p' } }

end LeanSweProofs.Io.Stdio.Model
