#!/usr/bin/env bash
# From lean/ after the default build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/dilate.py --check
python3 tools/odd/return_data.py --check
python3 tools/odd/eighteen.py --check
python3 tools/odd/verify_drift.py
lake env lean OddDilationTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v10.py "$tmp/inspection"
