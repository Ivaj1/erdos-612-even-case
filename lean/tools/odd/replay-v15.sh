#!/usr/bin/env bash
# From lean/, after build-v15.sh. Replay the v15 library modules only.
set -euo pipefail
export LEAN_NUM_THREADS=1
modules=()
for f in Odd/Rim*.lean; do
    path=${f%.lean}
    modules+=("${path//\//.}")
done
modules+=(OddRim)
echo "lake env leanchecker --verbose ${modules[*]}"
lake env leanchecker --verbose "${modules[@]}"
echo "Exit status 0"
