import Core.Assumptions
import LeanSwe.Uuid.Interface
import LeanSweProofs.Uuid.Properties

/-!
# Pure Error-Kind Impossibility Reductions for `LeanSwe.Uuid`

Derives the `NeverErrorKindPure` bridges for `fromRandomBytes`, `parse`, and `parseHex`
directly from `LeanSwe.Uuid.Properties`.
-/

namespace LeanSwe.Uuid.Proofs.Codec

open Core LeanSwe.Uuid

/-- `fromRandomBytes` never returns any error kind other than `.invalidLength`. -/
theorem fromRandomBytes_never (k : UuidErrorKind) (hk : .invalidLength ≠ k) (bs : ByteArray) :
    NeverErrorKindPure UuidError.kind k (LeanSwe.Uuid.fromRandomBytes bs) := by
  cases h : LeanSwe.Uuid.fromRandomBytes bs with
  | ok _ => trivial
  | error e =>
    change e.kind ≠ k
    by_cases hsz : bs.size = 16
    · obtain ⟨_, hok, _⟩ := Properties.fromRandomBytes_size_16 hsz
      rw [hok] at h; cases h
    · obtain ⟨_, herr, hkind, _⟩ := Properties.fromRandomBytes_ne_16 hsz
      rw [herr] at h; cases h; exact hkind ▸ hk

/-- `parse` never returns any error kind other than `.invalidFormat` or `.invalidVersion`. -/
theorem parse_never (k : UuidErrorKind) (h1 : .invalidFormat ≠ k) (h2 : .invalidVersion ≠ k) (s : String) :
    NeverErrorKindPure UuidError.kind k (LeanSwe.Uuid.parse s) := by
  cases h : LeanSwe.Uuid.parse s with
  | ok _ => trivial
  | error e =>
    change e.kind ≠ k
    rcases (Properties.parse_error_props h).1 with hk | hk <;> rw [hk] <;> assumption

/-- `parseHex` never returns any error kind other than `.invalidFormat` or `.invalidVersion`. -/
theorem parseHex_never (k : UuidErrorKind) (h1 : .invalidFormat ≠ k) (h2 : .invalidVersion ≠ k) (s : String) :
    NeverErrorKindPure UuidError.kind k (LeanSwe.Uuid.parseHex s) := by
  cases h : LeanSwe.Uuid.parseHex s with
  | ok _ => trivial
  | error e =>
    change e.kind ≠ k
    rcases (Properties.parseHex_error_props h).1 with hk | hk <;> rw [hk] <;> assumption

end LeanSwe.Uuid.Proofs.Codec
