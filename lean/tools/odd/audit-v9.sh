#!/usr/bin/env bash
# Run from lean/ after the default build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/shear_data.py 9 --check
python3 tools/odd/shear_data.py 8 --check
python3 tools/odd/shear_plan.py
python3 tools/odd/shear_dual.py
lake env lean OddShearTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v9.py "$tmp/inspection"
