import LeanSweProofs.World

namespace LeanSweProofs.Io.Stdio.Model

open LeanSweProofs.World

inductive Op where
  | readStdin (maxBytes : Nat) | writeStdout (bytes : ByteArray) | writeStderr (bytes : ByteArray)
  deriving BEq, DecidableEq

/-- Modeled stdio outcome. `.closed` excludes fatal host faults, and post-write peer close is
modeled as `.written` followed by `externalStep`. -/
inductive Outcome where
  | read (bytes : ByteArray) | written | closed
  deriving BEq, DecidableEq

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
