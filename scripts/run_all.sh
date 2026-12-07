#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 0 ]]; then
  echo "UNEXPECTED_ARG: $1" >&2
  exit 1
fi

dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd -- "$dir/.."

for tc in proofs/lean-toolchain harness/lean-toolchain; do
  cmp -s lean-toolchain "$tc" || { echo "TOOLCHAIN_MISMATCH: $tc" >&2; exit 1; }
done

LEAN_PATH="" lean -DwarningAsError=true --run "$dir/Audit.lean"
