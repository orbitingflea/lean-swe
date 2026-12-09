# lean-swe

Linux-only (`x86_64`, `aarch64`) Lean 4 repository for verified software packages with no external Lean dependencies.

## Layout

Three Lake packages enforce downward dependencies (`fuzz` -> `proofs` -> root):

- **Root (`.`):** Runtime modules under `LeanSwe/` (`LeanSwe.lean`).
- **`proofs/`:** Specifications, models, and proofs under `proofs/LeanSweProofs/` (`proofs/LeanSweProofs.lean`).
- **`fuzz/`:** Differential fuzzing package under `fuzz/Fuzz/` (suite registry in `fuzz/Fuzz/suites.json`, runner binary `leanswe-fuzz`).
- **`scripts/`:** Unified audit check run by `scripts/run_all.sh` via `scripts/Audit.lean` (manifest, imports, source allowlists, Lean honesty, extern and IR boundaries, layer isolation, and Layer 1 proof ban), plus package-independent shared fuzz runner code under `scripts/fuzz/`.

`scripts/Audit.lean` enforces cross-package `Types`, `Interface`, `Model`, and top-level `Proofs` and `Properties` boundaries. It limits direct imports to declared manifest dependencies and allows elaborated constant references across transitive public dependencies, so keep module-local helpers `private`.

See [REVIEW.md](REVIEW.md) for architecture and review guidelines.

## Build and Verify

```bash
lake build --wfail
lake -d proofs build --wfail
lake -d fuzz build --wfail
bash scripts/run_all.sh
LEANSWE_FS_REQUIRE_NS=1 fuzz/.lake/build/bin/leanswe-fuzz --all --steps 500
```

## License

Apache 2.0. See [LICENSE](LICENSE).
