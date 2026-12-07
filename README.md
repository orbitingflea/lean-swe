# lean-swe

Linux-only (`x86_64`, `aarch64`) Lean 4 repository for verified software packages with no external Lean dependencies.

## Layout

Three Lake packages enforce downward dependencies (`harness` -> `proofs` -> root):

- **Root (`.`):** Runtime modules under `LeanSwe/` (`LeanSwe.lean`).
- **`proofs/`:** Specifications, models, and proofs under `proofs/LeanSweProofs/` (`proofs/LeanSweProofs.lean`).
- **`harness/`:** Differential fuzzing package under `harness/Fuzz/` (suite registry in `harness/Fuzz/suites.json`, runner binary `leanswe-fuzz`).
- **`scripts/`:** Unified audit check run by `scripts/run_all.sh` via `scripts/Audit.lean` (manifest, imports, source allowlists, Lean honesty, extern and IR boundaries, layer isolation, and Layer 1 proof ban).

`scripts/Audit.lean` enforces cross-package `Types` and `Interface` boundaries on both direct imports and constant references, so keep module-local helpers `private`.

See [REVIEW.md](REVIEW.md) for architecture and review guidelines.

## Build and Verify

```bash
lake build --wfail
lake -d proofs build --wfail
lake -d harness build --wfail
bash scripts/run_all.sh
LEANSWE_FS_REQUIRE_NS=1 harness/.lake/build/bin/leanswe-fuzz --all --steps 500
```

## License

Apache 2.0. See [LICENSE](LICENSE).
