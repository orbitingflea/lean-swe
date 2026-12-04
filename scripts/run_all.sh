#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 0 ]]; then
  echo "UNEXPECTED_ARG: $1" >&2
  exit 1
fi

dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd -- "$dir/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

LEAN_PATH="" lean -R "$dir" -DwarningAsError=true \
  -o "$tmp/AuditCommon.olean" "$dir/AuditCommon.lean"

scripts=(
  CheckImportsComplete.lean
  CheckHonesty.lean
  CheckManifest.lean
  CheckExtern.lean
  CheckLayers.lean
  CheckLayer1NoProofs.lean
)

for script in "${scripts[@]}"; do
  LEAN_PATH="$tmp" lean -DwarningAsError=true --run "$dir/$script"
done

echo "ALL_CHECKS: ok"
