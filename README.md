# lean-swe

Linux-only (`x86_64`, `aarch64`) Lean 4 repository for verified software packages with no external Lean dependencies.

## Layout

Three Lake packages enforce downward dependencies (`harness` -> `proofs` -> root):

- **Root (`.`):** Runtime modules under `LeanSwe/` (`LeanSwe.lean`).
- **`proofs/`:** Specifications, models, and proofs under `proofs/LeanSweProofs/` (`proofs/LeanSweProofs.lean`).
- **`harness/`:** Differential fuzzing package under `harness/Fuzz/` (suite registry in `harness/Fuzz/suites.json`, runner binary `leanswe-fuzz`).
- **`scripts/`:** Audit checks run by `scripts/run_all.sh` (import completeness, Lean honesty, package manifest, extern boundary, layer isolation, and Layer 1 proof ban).

`scripts/CheckLayers.lean` enforces cross-package `Impl` and `Internal` isolation only on direct `import` edges, so in standard non-`module` Lean a downstream package with a declared dependency that imports `Interface` can still reference non-`private` constants when `Interface` transitively imports `Impl` or `Internal`. Although transitive Layer 1 to Layer 2, within-package DAG, pure-to-IO, and cross-model import checks still apply, callers should use only `Types` and `Interface` across packages and mark module-local helpers `private`.

See [REVIEW.md](REVIEW.md) for architecture and review guidelines.

## Build and Verify

```bash
lake build --wfail
lake -d proofs build --wfail
lake -d harness build --wfail
bash scripts/run_all.sh
harness/.lake/build/bin/leanswe-fuzz --all --steps 500
```

## License

Apache 2.0. See [LICENSE](LICENSE).
