#!/usr/bin/env bash
# From lean/, after build-v16.sh. Replay the v16 library modules only.
set -euo pipefail
export LEAN_NUM_THREADS=1
modules=()
for f in Odd/Port*.lean; do
    path=${f%.lean}
    modules+=("${path//\//.}")
done
modules+=(OddPort)
echo "lake env leanchecker --verbose ${modules[*]}"
lake env leanchecker --verbose "${modules[@]}"
echo "Exit status 0"
