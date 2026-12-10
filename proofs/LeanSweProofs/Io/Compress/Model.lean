import LeanSwe.Io.Compress.Types

/-!
Implementation-agnostic behavioral model for `LeanSwe.Io.Compress`.

A host environment supplies codec availability, a codec decoder oracle parameterized by an optional
byte output cap, deadline slack `timeoutSlackNs`, an optional upper bound `maxWorkNs` on completion
work, a codec-parameterized encoded-size bound `maxEncodedSize` (defaulting to `maxEncodedBound`),
and `allowCommandFailed` controlling whether runtime failures outside codec data validity (such as
loader limits or external signal termination) may yield `.error .commandFailed`. `step` validates
options and input bounds first, then applies `withinDeadline` to bound elapsed time against
`timeoutMs` plus `timeoutSlackNs`. When a codec is unavailable, `step` permits `.error
.toolNotFound`, or `.error .timedOut` when `timedOutAllowed` holds. Otherwise, `step` checks
compressed round-trip equivalence, `maxEncodedSize` headroom on compression `.error
.outputTooLarge`, and decoder agreement on decompression, allowing either `.error .corruptData` or
`.error .outputTooLarge` when the oracle returns `.corruptAfterLimit` under a configured output cap.
-/

namespace LeanSweProofs.Io.Compress.Model

open LeanSwe.Io.Compress

/-- Abstract outcome returned by the codec decoder oracle for a candidate byte stream.
`corruptAfterLimit` indicates that the stream produced more than the configured output cap before
hitting truncation, corruption, or a trailer error. -/
inductive DecodeOutcome where
  | ok (plain : ByteArray)
  | exceedsLimit
  | corruptAfterLimit
  | corrupt
  deriving BEq, DecidableEq, Inhabited

/-- Conservative upper bound on uncompressed framing overhead for an input of `inputSize` bytes. -/
def maxEncodedBound (inputSize : Nat) : Nat :=
  inputSize + inputSize / 512 + 256

/-- Abstract environment parameterizing stream compression and decompression transitions. -/
structure Env where
  available : Codec → Bool
  decode : Codec → Option Nat → ByteArray → DecodeOutcome
  timeoutSlackNs : Nat := 10_000_000_000
  /-- Optional upper bound in nanoseconds on operation work. When `some work`, `.error .timedOut` is
  permitted only if the requested timeout satisfies `deadlineNs ≤ work`. -/
  maxWorkNs : Option Nat := none
  /-- Codec-parameterized encoded size bound checked when compression returns `.error
  .outputTooLarge`. -/
  maxEncodedSize : Codec → Nat → Nat := fun _ => maxEncodedBound
  /-- Whether `step` accepts `.error .commandFailed` for runtime failures unrelated to input or
  codec stream validity, such as loader limits or external signal termination. -/
  allowCommandFailed : Bool := false

/-- Operations modeled for `LeanSwe.Io.Compress`. -/
inductive Op where
  | compress (codec : Codec) (input : ByteArray)
  | decompress (codec : Codec) (input : ByteArray)
  | compressWith (codec : Codec) (opts : CompressOptions) (input : ByteArray)
  | decompressWith (codec : Codec) (opts : DecompressOptions) (input : ByteArray)

/-- Observable result type of a modeled operation. -/
abbrev Outcome := Except CompressError ByteArray

private def outcomeEq : Outcome → Outcome → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

private def validLevel : Codec → Nat → Bool
  | .zstd, level => 1 ≤ level && level ≤ 19
  | .xz, level => level ≤ 9
  | .gzip, level => 1 ≤ level && level ≤ 9

private def validThreads : Codec → Nat → Bool
  | .zstd, threads => threads < UInt32.size
  | .xz, threads => threads ≤ 16384
  | .gzip, _ => false

/-- Return `true` when compression options and input byte length satisfy the API contract. -/
def validCompressInput (codec : Codec) (opts : CompressOptions) (input : ByteArray) : Bool :=
  opts.timeoutMs != some 0 &&
    opts.maxOutputBytes != some 0 &&
    opts.maxInputBytes.all (input.size ≤ ·) &&
    opts.level.all (validLevel codec) &&
    opts.threads.all (validThreads codec)

/-- Return `true` when decompression options and input byte length satisfy the API contract. -/
def validDecompressInput (opts : DecompressOptions) (input : ByteArray) : Bool :=
  opts.timeoutMs != some 0 &&
    opts.maxOutputBytes != some 0 &&
    opts.maxInputBytes.all (input.size ≤ ·)

private def withinDeadline (timeoutMs? : Option Nat) (elapsedNs slackNs : Nat) : Bool :=
  match timeoutMs? with
  | none => true
  | some ms => elapsedNs ≤ ms * 1_000_000 + slackNs

/-- Return `true` when `.error .timedOut` is permitted for `timeoutMs?` after `elapsedNs`
nanoseconds. Enforces `deadlineNs ≤ elapsedNs ≤ deadlineNs + slackNs`, where `slackNs` bounds
scheduling and teardown overshoot past the deadline, and requires `deadlineNs ≤ work` whenever
`maxWorkNs = some work`. -/
def timedOutAllowed (timeoutMs? : Option Nat) (elapsedNs slackNs : Nat)
    (maxWorkNs : Option Nat := none) : Bool :=
  match timeoutMs? with
  | none => false
  | some ms =>
    let deadlineNs := ms * 1_000_000
    maxWorkNs.all (deadlineNs ≤ ·) &&
      deadlineNs ≤ elapsedNs &&
      elapsedNs ≤ deadlineNs + slackNs

private def stepUnavailable (env : Env) (timeoutMs? : Option Nat) (elapsedNs : Nat)
    (out : Outcome) : Bool :=
  match out with
  | .error .toolNotFound => true
  | .error .timedOut =>
    timedOutAllowed timeoutMs? elapsedNs env.timeoutSlackNs env.maxWorkNs
  | _ => false

private def stepCompress (env : Env) (elapsedNs : Nat) (codec : Codec)
    (opts : CompressOptions) (input : ByteArray) (out : Outcome) : Bool :=
  if !validCompressInput codec opts input then
    outcomeEq out (.error .invalidInput)
  else if !withinDeadline opts.timeoutMs elapsedNs env.timeoutSlackNs then
    false
  else if !env.available codec then
    stepUnavailable env opts.timeoutMs elapsedNs out
  else
    match out with
    | .ok comp =>
      opts.maxOutputBytes.all (comp.size ≤ ·) && env.decode codec none comp == .ok input
    | .error .outputTooLarge =>
      match opts.maxOutputBytes with
      | some cap => cap < env.maxEncodedSize codec input.size
      | none => false
    | .error .timedOut =>
      timedOutAllowed opts.timeoutMs elapsedNs env.timeoutSlackNs env.maxWorkNs
    | .error .commandFailed =>
      env.allowCommandFailed
    | _ => false

private def stepDecompress (env : Env) (elapsedNs : Nat) (codec : Codec)
    (opts : DecompressOptions) (input : ByteArray) (out : Outcome) : Bool :=
  if !validDecompressInput opts input then
    outcomeEq out (.error .invalidInput)
  else if !withinDeadline opts.timeoutMs elapsedNs env.timeoutSlackNs then
    false
  else if !env.available codec then
    stepUnavailable env opts.timeoutMs elapsedNs out
  else
    match out with
    | .error .timedOut =>
      timedOutAllowed opts.timeoutMs elapsedNs env.timeoutSlackNs env.maxWorkNs
    | .error .commandFailed =>
      env.allowCommandFailed
    | _ =>
      match env.decode codec opts.maxOutputBytes input with
      | .ok plain => opts.maxOutputBytes.all (plain.size ≤ ·) && outcomeEq out (.ok plain)
      | .exceedsLimit => opts.maxOutputBytes.isSome && outcomeEq out (.error .outputTooLarge)
      | .corruptAfterLimit =>
        outcomeEq out (.error .corruptData) ||
          (opts.maxOutputBytes.isSome && outcomeEq out (.error .outputTooLarge))
      | .corrupt => outcomeEq out (.error .corruptData)

/-- Check whether `out` observed after `elapsedNs` nanoseconds satisfies the contract for `op`. -/
def step (env : Env) (elapsedNs : Nat) (op : Op) (out : Outcome) : Bool :=
  match op with
  | .compress codec input => stepCompress env elapsedNs codec {} input out
  | .decompress codec input => stepDecompress env elapsedNs codec {} input out
  | .compressWith codec opts input => stepCompress env elapsedNs codec opts input out
  | .decompressWith codec opts input => stepDecompress env elapsedNs codec opts input out

end LeanSweProofs.Io.Compress.Model
