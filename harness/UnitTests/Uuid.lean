import LeanSwe.Uuid.Interface

/-!
# Deterministic Compile-Time Unit Tests for `LeanSwe.Uuid`

Concrete RFC 4122 v4 formatting, parsing, case-insensitivity, bit-stamping,
rejection, and `mapRawError` input-output checks against `LeanSwe.Uuid.Interface`.
Error checks verify `kind`, `errnoCode`, and non-empty `message` without pinning
exact English phrasing.
-/

namespace UnitTests.Uuid

open LeanSwe.Uuid

private def isOkEq (expected : Uuid) : Except UuidError Uuid → Bool
  | .ok u => u == expected
  | .error _ => false

private def isErrWithKind {α : Type} (expected : UuidErrorKind) : Except UuidError α → Bool
  | .ok _ => false
  | .error e => e.kind == expected && !e.message.isEmpty

private def sampleBytes : ByteArray :=
  ByteArray.mk #[0x55, 0x0e, 0x84, 0x00, 0xe2, 0x9b, 0x41, 0xd4,
                 0xa7, 0x16, 0x44, 0x66, 0x55, 0x44, 0x00, 0x00]

private def sampleUuid : Uuid := { bytes := sampleBytes }

private def zeroV4Uuid : Uuid :=
  { bytes := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0x40, 0, 0x80, 0, 0, 0, 0, 0, 0, 0] }

private def maxV4Uuid : Uuid :=
  { bytes := ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x4f, 0xff,
                            0xbf, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] }

-- Formatting (`toString` and `toHex`)
example : toString sampleUuid = "550e8400-e29b-41d4-a716-446655440000" := by decide
example : toHex sampleUuid = "550e8400e29b41d4a716446655440000" := by decide
example : toString zeroV4Uuid = "00000000-0000-4000-8000-000000000000" := by decide
example : toHex zeroV4Uuid = "00000000000040008000000000000000" := by decide
example : toString maxV4Uuid = "ffffffff-ffff-4fff-bfff-ffffffffffff" := by decide
example : toHex maxV4Uuid = "ffffffffffff4fffbfffffffffffffff" := by decide
example : LeanSwe.Uuid.toString { bytes := ByteArray.mk #[0x01, 0xaf] } = "01af" := by decide
example : toHex { bytes := ByteArray.mk #[0x01, 0xaf] } = "01af" := by decide
example : toHex { bytes := ByteArray.mk (Array.replicate 16 0x12) } = "12121212121212121212121212121212" := by decide

-- Canonical parsing (`parse`) and `isValid` (lowercase, uppercase, mixed-case, all v4 variants)
example : isOkEq sampleUuid (parse "550e8400-e29b-41d4-a716-446655440000") = true := by decide
example : isOkEq sampleUuid (parse "550E8400-E29B-41D4-A716-446655440000") = true := by decide
example : isOkEq sampleUuid (parse "550e8400-E29B-41d4-A716-446655440000") = true := by decide
example : isOkEq zeroV4Uuid (parse "00000000-0000-4000-8000-000000000000") = true := by decide
example : isOkEq maxV4Uuid (parse "ffffffff-ffff-4fff-bfff-ffffffffffff") = true := by decide
example : isValid "550e8400-e29b-41d4-a716-446655440000" = true := by decide
example : isValid "550E8400-E29B-41D4-A716-446655440000" = true := by decide
example : isValid "550e8400-E29B-41d4-A716-446655440000" = true := by decide
example : isValid "00000000-0000-4000-9000-000000000000" = true := by decide
example : isValid "00000000-0000-4000-a000-000000000000" = true := by decide
example : isValid "00000000-0000-4000-B000-000000000000" = true := by decide

-- Compact hex parsing (`parseHex`)
example : isOkEq sampleUuid (parseHex "550e8400e29b41d4a716446655440000") = true := by decide
example : isOkEq sampleUuid (parseHex "550E8400E29B41D4A716446655440000") = true := by decide
example : isOkEq sampleUuid (parseHex "550e8400E29B41d4A716446655440000") = true := by decide
example : isOkEq zeroV4Uuid (parseHex "00000000000040008000000000000000") = true := by decide
example : isOkEq maxV4Uuid (parseHex "FFFFFFFFFFFF4FFFBFFFFFFFFFFFFFFF") = true := by decide

-- `fromRandomBytes` bit-stamping and wrong-length rejection
example : isOkEq zeroV4Uuid (fromRandomBytes (ByteArray.mk (Array.replicate 16 0x00))) = true := by decide
example : isOkEq maxV4Uuid (fromRandomBytes (ByteArray.mk (Array.replicate 16 0xff))) = true := by decide
example :
    isOkEq sampleUuid
      (fromRandomBytes (ByteArray.mk #[0x55, 0x0e, 0x84, 0x00, 0xe2, 0x9b, 0xf1, 0xd4,
                                       0x27, 0x16, 0x44, 0x66, 0x55, 0x44, 0x00, 0x00])) = true := by decide
example : isErrWithKind .invalidLength (fromRandomBytes ByteArray.empty) = true := by decide
example : isErrWithKind .invalidLength (fromRandomBytes (ByteArray.mk (Array.replicate 15 0xab))) = true := by decide
example : isErrWithKind .invalidLength (fromRandomBytes (ByteArray.mk (Array.replicate 17 0xab))) = true := by decide

-- Wrong lengths rejected with `.invalidFormat`
example : isErrWithKind .invalidFormat (parse "") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e8400-e29b-41d4-a716-44665544000") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e8400-e29b-41d4-a716-4466554400000") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e8400e29b41d4a716446655440000") = true := by decide
example : isValid "550e8400e29b41d4a716446655440000" = false := by decide
example : isErrWithKind .invalidFormat (parseHex "") = true := by decide
example : isErrWithKind .invalidFormat (parseHex "550e8400e29b41d4a71644665544000") = true := by decide
example : isErrWithKind .invalidFormat (parseHex "550e8400e29b41d4a7164466554400000") = true := by decide
example : isErrWithKind .invalidFormat (parseHex "550e8400-e29b-41d4-a716-446655440000") = true := by decide

-- Missing / misplaced hyphens rejected with `.invalidFormat`
example : isErrWithKind .invalidFormat (parse "550e8400_e29b-41d4-a716-446655440000") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e8400-e29b_41d4-a716-446655440000") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e8400-e29b-41d4_a716-446655440000") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e8400-e29b-41d4-a716_446655440000") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e840-0e29b-41d4-a716-446655440000") = true := by decide

-- Non-hex characters rejected with `.invalidFormat`
example : isErrWithKind .invalidFormat (parse "550g8400-e29b-41d4-a716-446655440000") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e8400-e29b-41d4-a716-44665544000G") = true := by decide
example : isErrWithKind .invalidFormat (parse "550e8400-e29b-41d4-a716-44665544000 ") = true := by decide
example : isErrWithKind .invalidFormat (parseHex "550e8400e29b41d4a71644665544000z") = true := by decide
example : isValid "550g8400-e29b-41d4-a716-446655440000" = false := by decide

-- Wrong version nibbles (v0, v1, v3, v5) rejected with `.invalidVersion`
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-01d4-a716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-11d4-a716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-31d4-a716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-51d4-a716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parseHex "550e8400e29b11d4a716446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parseHex "550e8400e29b31d4a716446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parseHex "550e8400e29b51d4a716446655440000") = true := by decide

-- Wrong variant bits (`0xxx`, `110x`, `111x`) rejected with `.invalidVersion`
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-41d4-0716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-41d4-7716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-41d4-c716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-41d4-d716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-41d4-e716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parse "550e8400-e29b-41d4-f716-446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parseHex "550e8400e29b41d40716446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parseHex "550e8400e29b41d4c716446655440000") = true := by decide
example : isErrWithKind .invalidVersion (parseHex "550e8400e29b41d4f716446655440000") = true := by decide

-- `mapRawError`: kind, errnoCode, non-empty fallback when `detail = ""`, preserves explicit `detail`
example :
    let e := mapRawError (.osError 22 "")
    e.kind == .entropyFailed && e.errnoCode == some 22 && !e.message.isEmpty := by decide
example :
    mapRawError (.osError 11 "EAGAIN") =
      { kind := .entropyFailed, errnoCode := some 11, message := "EAGAIN" } := by decide
example :
    let e := mapRawError (.shortRead 8 "")
    e.kind == .entropyFailed && e.errnoCode == none && !e.message.isEmpty := by decide
example :
    mapRawError (.shortRead 0 "exhausted") =
      { kind := .entropyFailed, errnoCode := none, message := "exhausted" } := by decide
example :
    let e := mapRawError (.userError "")
    e.kind == .entropyFailed && e.errnoCode == none && !e.message.isEmpty := by decide
example :
    mapRawError (.userError "entropy failure") =
      { kind := .entropyFailed, errnoCode := none, message := "entropy failure" } := by decide

end UnitTests.Uuid
