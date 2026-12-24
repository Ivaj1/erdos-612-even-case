#!/usr/bin/env bash
# Run from lean/ after lake build. Pass --node to check the offline viewer.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection" "$tmp/rows"; rmdir "$tmp"' EXIT
for t in 8 9; do
    python3 tools/odd/pulse_data.py "$t" --check
done
for mod in ramp path short; do
    python3 "tools/odd/${mod}_data.py" --check
done
lake env lean OddReducedTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v4.py "$tmp/inspection"
lake env lean --run ExportReduced.lean > "$tmp/rows"
python3 tools/odd/reduced.py --lean "$tmp/rows" "$@"
