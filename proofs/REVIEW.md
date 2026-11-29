# Layer 2 Review Guide (`proofs/`)

`proofs/LeanSweProofs/` holds optional specifications (`Model`, `Properties`) and machine-checked proofs (`Proofs`).

## Must-Check Rules
- **Proofs and tests are optional:** `Model.lean`, `Properties.lean`, `obeys_model`, and `harness/UnitTests/` are all optional. Unit tests are encouraged where helpful, never required; do not demand adding `Properties.lean` theorems or unit tests when deleting dead or toy proof code.
- **Plain-English summary first:** require a brief plain-English summary of abstract state and transition rules at the top of `Model.lean` (or the PR description) before Lean code.
- **Keep trust-boundary OS contracts small, relational, and fuzzed:** direct OS/C/CLI trust boundaries use concise relational `Model.lean` contracts (such as `Uuid/Model.lean` and `Time/Model.lean`) backed directly by real-OS fuzzing, never un-fuzzed hand-written `Model/Refines.lean` assumptions.
- **No toy simulators, duplicated pure code, or optimizations in `Model.lean`:** reject toy SQL/Git/VFS engines (such as `VfsState`), mirrored pure formatting/parsing/helper implementations, caching, or performance tricks inside `Model`. Models specify observable contracts only.
- **Drop fatal/impossible OS error branches:** omit unrecoverable OS failures rather than modeling them.
- **Never pin exact English error strings:** assert error `kind` and non-empty message (`!err.message.isEmpty`), never literal English phrasing.
- **Strict cross-package proof reuse:** a `Proofs` module may import only a declared **direct** dependency's top-level `LeanSweProofs.<Dep>.Proofs` or `LeanSweProofs.<Dep>.Properties` to reuse public `theorem`s. Reject cross-package `Impl`/`SysBridge`/`.Internal.` reach-ins, non-proof helper `def` reuse, transitive/undeclared deps, or proof constants in `obeys_model` signatures.
- **Model LOC check:** manually compare `Model` LOC against the upfront estimate in the PR/task (no CI line-cap rules).
