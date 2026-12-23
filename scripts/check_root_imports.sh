#!/usr/bin/env bash
# Verify all .lean files are imported by the root file: `scripts/check_root_imports.sh [LIB...]`
# (default: PadicHodge). Runs `lake exe mk_all --lib LIB --git --check`.
set -euo pipefail
cd "$(dirname "$0")/.."

libs=("$@")
[ "${#libs[@]}" -gt 0 ] || libs=(PadicHodge)
failed=0
for lib in "${libs[@]}"; do
  lake exe mk_all --lib "$lib" --git --check || failed=1
done
exit "$failed"
