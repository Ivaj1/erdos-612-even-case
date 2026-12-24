#!/usr/bin/env bash
# From lean/ after lake build. Replay the proofs against the pinned imports.
set -euo pipefail
export LEAN_NUM_THREADS=1
for file in Odd/*.lean OddClassification.lean; do
    mod=${file%.lean}
    mod=${mod//\//.}
    echo "Replaying $mod"
    lake env leanchecker --verbose "$mod"
done
