#!/usr/bin/env bash
# Optional staged build for memory-limited hosts. Start in lean/.
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake build Classification
lake build Odd.Small Odd.Exact
lake build Odd.Window Odd.Quick
for file in Odd/Data*.lean Odd/K*Gap.lean Odd/K*Negative.lean; do
    mod=${file%.lean}
    lake build "${mod//\//.}"
done
lake build
lake env lean OddTests.lean
