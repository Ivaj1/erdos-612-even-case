#!/usr/bin/env bash
# Run from lean/ after the default build.
set -euo pipefail
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -f "$tmp/inspection"; rmdir "$tmp"' EXIT
python3 tools/odd/barriers.py
lake env lean OddDischargeTests.lean | tee "$tmp/inspection"
python3 tools/odd/check_v7.py "$tmp/inspection"
