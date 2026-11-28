import LeanSwe.Uuid.Types

/-!
# Stateful Behavior Model for `LeanSwe.Uuid`

## Plain-English Summary
- **Abstract state (`UuidModelState`):** tracks `seen : List Uuid`, the list of UUIDs
  already issued during the execution. `pkgWf` requires `seen.length < 2 ^ 122`, so at
  least one unseen RFC 4122 version 4 UUID remains available.
- **Transition rules (`allowedPkgStep`):** on a healthy host, `getUuid` must succeed
  with a valid 16-byte RFC 4122 v4 UUID (`isValidV4Uuid u = true`, version nibble `4`
  and variant `10xx`) that is absent from `seen`, and prepend `u` onto `seen`. Errors
  are disallowed on a healthy host.
- **Pure codec operations:** `mapRawError`, `fromRandomBytes`, `toString`, `toHex`,
  `parse`, `parseHex`, and `isValid` are specified directly by algebraic theorems in
  `LeanSweProofs.Uuid.Properties` and unit tests in `harness/UnitTests/Uuid.lean`
  rather than duplicated here.
-/

namespace LeanSwe.Uuid.Model

/-- Return `true` iff `u` is a 16-byte RFC 4122 version 4 UUID. -/
def isValidV4Uuid (u : Uuid) : Bool :=
  u.bytes.size == 16 &&
  (u.bytes[6]! &&& (0xF0 : UInt8)) == (0x40 : UInt8) &&
  (u.bytes[8]! &&& (0xC0 : UInt8)) == (0x80 : UInt8)

/-- Total number of distinct RFC 4122 version 4 UUID values (`2 ^ 122`). -/
def maxValidV4Uuids : Nat := 2 ^ 122

/-- Caller-facing abstract state for `LeanSwe.Uuid`, tracking the list of already-issued UUIDs. -/
structure UuidModelState where
  /-- UUIDs already issued in this execution; future `getUuid` calls must never repeat any entry. -/
  seen : List Uuid := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Well-formedness guard on `UuidModelState`: at least one unseen RFC 4122 v4 UUID remains available. -/
def pkgWf (s : UuidModelState) : Bool :=
  decide (s.seen.length < maxValidV4Uuids)

/-- Public effectful request sum for `UuidApiM` single-step refinement. -/
inductive PkgStepReq where
  /-- Generate a fresh RFC 4122 UUIDv4 via `UuidApiM.getUuid`. -/
  | getUuid
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Public effectful output sum for `UuidApiM` single-step refinement. -/
inductive PkgStepOut where
  /-- Outcome of `UuidApiM.getUuid`. -/
  | getUuid (res : Except UuidError Uuid)
  deriving Repr, Inhabited

/-- Execute one `PkgStepReq` against an arbitrary `UuidApiM (StateM W)`. -/
def execPkgStep {W : Type} (api : UuidApiM (StateM W)) : PkgStepReq → StateM W PkgStepOut
  | .getUuid => .getUuid <$> api.getUuid

/-- Allowed `UuidApiM` single-step relation over `UuidModelState`. -/
def allowedPkgStep (s : UuidModelState) (req : PkgStepReq) (out : PkgStepOut)
    (s' : UuidModelState) : Prop :=
  match req, out with
  | .getUuid, .getUuid (.ok u) =>
    isValidV4Uuid u = true ∧
    u ∉ s.seen ∧
    s'.seen = u :: s.seen
  | .getUuid, .getUuid (.error _) => False

end LeanSwe.Uuid.Model
