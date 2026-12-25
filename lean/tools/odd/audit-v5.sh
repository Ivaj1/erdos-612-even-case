#!/usr/bin/env bash
# Run from lean/ after lake build. Use --node to exercise the HTML.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection" "$tmp/rows"; rmdir "$tmp"' EXIT
for mod in ribbons exceptional four_direct sixteen; do
    python3 "tools/odd/${mod}.py" --check
done
for t in 4 5 6 7; do
    python3 tools/odd/half_data.py "$t" --check
done
for t in 8 9; do
    python3 tools/odd/joint_data.py "$t" --check
done
lake env lean OddProgressTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v5.py "$tmp/inspection"
lake env lean --run ExportProgress.lean > "$tmp/rows"
python3 tools/odd/progress.py --lean "$tmp/rows" "$@"
