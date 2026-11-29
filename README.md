# lean-swe

Linux-only (`x86_64`, `aarch64`) Lean 4 monorepo of verified software engineering packages, combining pure Lean implementations, thin local C shims, machine-checked specifications and proofs, and real-OS differential fuzzing with no external Lean dependencies.

## Layout

Three Lake packages enforce one-way downward dependencies (`harness` -> `proofs` -> root):

- **Root (`.`):** Layer 1 runtime in `Core/` (shared contract combinators) and `LeanSwe/<Package>/` (`Types.lean`, `Interface.lean`, `Impl.lean`, optional `SysBridge.lean`, and C shims under `c/`).
- **`proofs/`:** Layer 2 specifications and proofs in `proofs/LeanSweProofs/<Package>/` (`Model.lean`, `Properties.lean`, `Proofs.lean`, and optional `SpecTests.lean` / `SpecMutants.lean`).
- **`harness/`:** Layer 3 verification harness (`Fuzz/`, `ModelMutants/`, and `UnitTests/`), building the `leanswe-fuzz` runner.

## Build

```bash
lake build
lake -d proofs build
lake -d harness build
harness/.lake/build/bin/leanswe-fuzz --smoke
```

## License

`lean-swe` is released under the Apache License 2.0. See [LICENSE](LICENSE) for the full license text. The bundled SQLite amalgamation in `LeanSwe/Sqlite/c/sqlite3.c` and `LeanSwe/Sqlite/c/sqlite3.h` is in the public domain, and both files disclaim copyright.
