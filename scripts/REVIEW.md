# Audit & Tooling Review Guide (`scripts/`)

`scripts/` enforces repository-wide import hygiene, compiled `.olean` trust soundness, FFI thinness, and spec-lock gates.

## Must-Check Rules
- **Keep checkers slim (~150-300 lines):** drive checks directly from compiled `.olean` environments and data files (`scripts/package_manifest.json`, `harness/Fuzz/suites.json`). Never hardcode package names or per-package allowlists.
- **Rely on code review over adversarial sandboxes:** enforce core trust invariants (standard axioms only; zero custom axioms, `sorry`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[csimp]`, `@[export]`; strict `@[extern]` boundaries), without building compiler-internal AST/bytecode verifiers or source-syntax sandboxes.
- **Keep specs and tests optional:** never require `Model`, `Properties`, `obeys_model`, or `UnitTests` in scripts; enforce manifest parity, cycle-free `deps`, and declared `fuzz_suite` validity.
- **Fail closed on malformed inputs:** parse errors, missing `.olean` files, unknown flags, and malformed coverage logs must exit non-zero.
- **Lightweight pure unit tests:** test pure CLI, manifest, and log-parsing helpers in-process (`TrustAudit.lean --self-test`, `CheckImports.lean --self-test`, `scripts/test_*.py`); avoid temp-dir `lean -o` compiler subprocess harnesses.
- **Clean execution:** Lean scripts must pass `lean -DwarningAsError=true --run`, clean up any temporary directories in `finally` blocks, and never commit `scripts/__pycache__/`.
