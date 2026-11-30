import LeanSwe.Uuid.Types

/-!
# Behavior Model for `LeanSwe.Uuid`

Logical contract covering both callable impure functions exported by `LeanSwe.Uuid`
(`getUuid` and `v4`). Pure hex codec and bit-stamping helpers (`fromRandomBytes`,
`toString`, `toHex`, `parse`, `parseHex`, `isValid`) are intentionally left unmodeled
because their implementations are concise and clearer than a mirrored model.

- **Abstract state (`UuidModelState`):** tracks `seen : List Uuid`, the already-issued
  UUIDs shared across `getUuid` and `v4`.
- **Uniqueness assumption:** `allowedStep` forbids duplicate outputs (`!s.seen.contains u`)
  while `pkgWf s` holds (`s.seen.length < 2 ^ 122`). This idealizes a 122-bit CSPRNG,
  where a uniform source has birthday collision probability around `k^2 / 2^123` over
  `k` draws; cryptographic unpredictability is outside a per-step relation.
- **Per-call entropy availability (`entropyAvailable : Bool`):** unlatched environmental
  assumption for each call (no permanent post-success latch):
  - When `entropyAvailable = true`, `getUuid` and `v4` must return `.ok u` where `u` is
    a 16-byte RFC 9562/4122 version 4 UUID (version nibble `4` in byte 6, variant bits
    `10xx` in byte 8) absent from `seen`, prepending `u` to `seen`. Errors are forbidden.
  - When `entropyAvailable = false` (covering pre-initialization `EINTR` exhaustion on
    `getrandom(2)`, `ENOSYS`, `EMFILE`/`EIO` on `/dev/urandom`, or `EINTR` exhaustion on
    buffered `getrandom(2)` reads larger than 256 bytes), `.error e` is permitted iff
    `e.kind = .entropyFailed` and `!e.message.isEmpty`, leaving `seen` unchanged, and
    `.ok u` (e.g. from buffered entropy) remains permitted under the same v4 uniqueness
    rule. `errnoCode` and exact message phrasing remain unconstrained for any backend.
-/

namespace LeanSwe.Uuid.Model

/-- Return `true` iff `u` has exact length 16 with RFC 9562/4122 v4 version (`0x40..0x4F`) and variant (`0x80..0xBF`) bits. -/
def isValidV4Uuid (u : Uuid) : Bool :=
  u.bytes.size == 16 &&
  (u.bytes[6]! &&& (0xF0 : UInt8)) == (0x40 : UInt8) &&
  (u.bytes[8]! &&& (0xC0 : UInt8)) == (0x80 : UInt8)

/-- Return `true` iff `e` satisfies the logical entropy-failure contract without pinning errno codes or wording. -/
def isValidEntropyError (e : UuidError) : Bool :=
  e.kind == .entropyFailed && !e.message.isEmpty

/-- Total number of distinct RFC 9562/4122 version 4 UUID values (`2 ^ 122`). -/
def maxValidV4Uuids : Nat := 2 ^ 122

/-- Caller-facing logical state for `LeanSwe.Uuid`. -/
structure UuidModelState where
  /-- UUIDs already issued in this execution; future successful draws must not repeat any entry. -/
  seen : List Uuid := []
  deriving Repr, BEq, Inhabited

/-- Well-formedness guard: at least one unseen RFC 9562/4122 v4 UUID remains available. -/
def pkgWf (s : UuidModelState) : Bool :=
  decide (s.seen.length < maxValidV4Uuids)

/-- Callable impure operations exported by `LeanSwe.Uuid`. -/
inductive UuidReq where
  /-- `LeanSwe.Uuid.getUuid`. -/
  | getUuid
  /-- `LeanSwe.Uuid.v4` (alias of `getUuid`). -/
  | v4
  deriving Repr, BEq, Inhabited

/-- Logical single-step relation (`some s'` iff `out` is permitted from `s` given per-call `entropyAvailable`). -/
def allowedStep (entropyAvailable : Bool) (s : UuidModelState) (req : UuidReq)
    (out : Except UuidError Uuid) : Option UuidModelState :=
  match req, out with
  | .getUuid, .ok u | .v4, .ok u =>
    if isValidV4Uuid u && !s.seen.contains u then
      some { seen := u :: s.seen }
    else
      none
  | .getUuid, .error e | .v4, .error e =>
    if !entropyAvailable && isValidEntropyError e then
      some s
    else
      none

end LeanSwe.Uuid.Model
