import LeanSwe.Time.Interface

/-!
# Deterministic Compile-Time Unit Tests for `LeanSwe.Time`

Concrete input-output checks against `LeanSwe.Time.Interface` covering Unix epoch,
pre-epoch `-1ns`, leap-year and non-leap-year calendar boundaries, negative years,
`-0000` rejection, ISO 8601 lowercase `t`/`z`, timezone offsets, fractional-second
right-padding, malformed input rejections, monotonic duration/deadline/expiry helpers,
and midnight UTC date/timestamp boundaries. Error checks verify `kind` and non-empty
`message` without pinning literal English phrasing.
-/

namespace UnitTests.Time

open Std.Time
open LeanSwe.Time

private def tsOfNs (ns : Int) : Timestamp :=
  Timestamp.ofNanosecondsSinceUnixEpoch (Nanosecond.Offset.ofInt ns)

private def durOfNs (ns : Int) : Duration :=
  Duration.ofNanoseconds (Nanosecond.Offset.ofInt ns)

private def dateOfDay (day : Int) : PlainDate :=
  PlainDate.ofEpochDay (Day.Offset.ofInt day)

private def isOkEq {α : Type} [BEq α] (expected : α) : Except TimeError α → Bool
  | .ok v => v == expected
  | .error _ => false

private def isInvalidFormat {α : Type} : Except TimeError α → Bool
  | .ok _ => false
  | .error e => e.kind == .invalidFormat && !e.message.isEmpty

-- Unix epoch formatting (`1970-01-01T00:00:00.000000000Z`)
example : formatUtcIso8601 (tsOfNs 0) = "1970-01-01T00:00:00.000000000Z" := by decide
example : formatUtcCompact (tsOfNs 0) = "19700101T000000Z" := by decide
example : formatUtcDate (dateOfDay 0) = "1970-01-01" := by decide

-- Pre-epoch `-1ns` (`1969-12-31T23:59:59.999999999Z`)
example : formatUtcIso8601 (tsOfNs (-1)) = "1969-12-31T23:59:59.999999999Z" := by decide
example : formatUtcCompact (tsOfNs (-1)) = "19691231T235959Z" := by decide
example : formatUtcDate (dateOfDay (-1)) = "1969-12-31" := by decide

-- Extended years outside `-9999..9999` (`10000-01-01`, `11970-01-01`, `-10000-01-01`)
example : formatUtcDate (dateOfDay 2932897) = "10000-01-01" := by decide
example : formatUtcIso8601 (tsOfNs 315569520000000000000) = "11970-01-01T00:00:00.000000000Z" := by decide
example : formatUtcCompact (tsOfNs 315569520000000000000) = "119700101T000000Z" := by decide
example : formatUtcDate (dateOfDay (-4371953)) = "-10000-01-01" := by decide
example : formatUtcCompact (tsOfNs ((-4371953) * 86400000000000)) = "-100000101T000000Z" := by decide

-- Leap-year acceptance (`2024-02-29` = epoch day 19782, `2000-02-29` = epoch day 11016)
example : formatUtcDate (dateOfDay 19782) = "2024-02-29" := by decide
example : formatUtcDate (dateOfDay 11016) = "2000-02-29" := by decide
example : isOkEq (dateOfDay 19782) (parseUtcDate "2024-02-29") = true := by decide
example : isOkEq (dateOfDay 11016) (parseUtcDate "2000-02-29") = true := by decide
example : isOkEq (tsOfNs (19782 * 86400000000000)) (parseUtcIso8601 "2024-02-29T00:00:00Z") = true := by decide
example : isOkEq (tsOfNs (11016 * 86400000000000)) (parseUtcIso8601 "2000-02-29T00:00:00Z") = true := by decide

-- Non-leap-year rejections (`2023-02-29`, `1900-02-29`)
example : isInvalidFormat (parseUtcDate "2023-02-29") = true := by decide
example : isInvalidFormat (parseUtcDate "1900-02-29") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2023-02-29T00:00:00Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "1900-02-29T00:00:00Z") = true := by decide

-- Negative year `-0001-12-31` (epoch day -719529) accepted vs `-0000-01-01` rejected
example : formatUtcDate (dateOfDay (-719529)) = "-0001-12-31" := by decide
example : isOkEq (dateOfDay (-719529)) (parseUtcDate "-0001-12-31") = true := by decide
example :
    isOkEq (tsOfNs ((-719529) * 86400000000000 + 86399999999999))
      (parseUtcIso8601 "-0001-12-31T23:59:59.999999999Z") = true := by decide
example : isInvalidFormat (parseUtcDate "-0000-01-01") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "-0000-01-01T00:00:00Z") = true := by decide

-- ISO 8601 lowercase `t`/`z` and timezone offsets (`+05:30`, `-08:00`, `+01:02:03`, `-00:00`)
example : isOkEq (tsOfNs 0) (parseUtcIso8601 "1970-01-01t00:00:00z") = true := by decide
example : isOkEq (tsOfNs 0) (parseUtcIso8601 "1970-01-01T00:00:00-00:00") = true := by decide
example : isOkEq (tsOfNs 0) (parseUtcIso8601 "1970-01-01T05:30:00+05:30") = true := by decide
example : isOkEq (tsOfNs 0) (parseUtcIso8601 "1969-12-31T16:00:00-08:00") = true := by decide
example : isOkEq (tsOfNs 0) (parseUtcIso8601 "1970-01-01T01:02:03+01:02:03") = true := by decide

-- Fractional seconds right-padding (`1`, `3`, `6`, `9` digits)
example : isOkEq (tsOfNs 500000000) (parseUtcIso8601 "1970-01-01T00:00:00.5Z") = true := by decide
example : isOkEq (tsOfNs 123000000) (parseUtcIso8601 "1970-01-01T00:00:00.123Z") = true := by decide
example : isOkEq (tsOfNs 123456000) (parseUtcIso8601 "1970-01-01T00:00:00.123456Z") = true := by decide
example : isOkEq (tsOfNs 123456789) (parseUtcIso8601 "1970-01-01T00:00:00.123456789Z") = true := by decide

-- Malformed ISO 8601 and date rejections (`.invalidFormat` + non-empty message)
example : isInvalidFormat (parseUtcIso8601 "") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01 00:00:00Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:00:00.Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:00:00.1234567890Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T24:00:00Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:60:00Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:00:60Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-00-01T00:00:00Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-13-01T00:00:00Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-00T00:00:00Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-32T00:00:00Z") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:00:00+24:00") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:00:00+00:60") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:00:00+00:00:60") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:00:00") = true := by decide
example : isInvalidFormat (parseUtcIso8601 "2026-01-01T00:00:00Zx") = true := by decide
example : isInvalidFormat (parseUtcDate "") = true := by decide
example : isInvalidFormat (parseUtcDate "2026-00-01") = true := by decide
example : isInvalidFormat (parseUtcDate "2026-13-01") = true := by decide
example : isInvalidFormat (parseUtcDate "2026-01-00") = true := by decide
example : isInvalidFormat (parseUtcDate "2026-01-32") = true := by decide
example : isInvalidFormat (parseUtcDate "2026/01/01") = true := by decide
example : isInvalidFormat (parseUtcDate "2026-01-01x") = true := by decide

-- `elapsedDuration` (forward, equal, backward clamped to 0)
example : elapsedDuration 100 250 = durOfNs 150 := by decide
example : elapsedDuration 100 100 = 0 := by decide
example : elapsedDuration 250 100 = 0 := by decide

-- `deadlineNanos` (positive, zero, negative clamped to `startMono`)
example : deadlineNanos 1000 (durOfNs 5000000) = 5001000 := by decide
example : deadlineNanos 1000 0 = 1000 := by decide
example : deadlineNanos 1000 (durOfNs (-5000000)) = 1000 := by decide

-- `isMonoExpired` (before, equal, after)
example : isMonoExpired 99 100 = false := by decide
example : isMonoExpired 100 100 = true := by decide
example : isMonoExpired 101 100 = true := by decide

-- `utcDateOfTimestamp` and `timestampOfUtcDate` at midnight and `midnight - 1ns`
example : timestampOfUtcDate (dateOfDay 0) = tsOfNs 0 := by decide
example : utcDateOfTimestamp (tsOfNs 0) = dateOfDay 0 := by decide
example : utcDateOfTimestamp (tsOfNs (-1)) = dateOfDay (-1) := by decide
example : timestampOfUtcDate (dateOfDay 19782) = tsOfNs (19782 * 86400000000000) := by decide
example : utcDateOfTimestamp (timestampOfUtcDate (dateOfDay 19782)) = dateOfDay 19782 := by decide
example :
    utcDateOfTimestamp (tsOfNs ((timestampOfUtcDate (dateOfDay 19782)).toNanosecondsSinceUnixEpoch.val - 1)) =
      dateOfDay 19781 := by decide

end UnitTests.Time
