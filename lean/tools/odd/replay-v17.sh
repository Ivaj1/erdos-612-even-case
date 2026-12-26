#!/usr/bin/env bash
# From lean/, after build-v17.sh. Replay the v17 library modules only.
set -euo pipefail
export LEAN_NUM_THREADS=1
modules=()
for f in Odd/Cross*.lean; do
    path=${f%.lean}
    modules+=("${path//\//.}")
done
modules+=(OddCross)
echo "lake env leanchecker --verbose ${modules[*]}"
lake env leanchecker --verbose "${modules[@]}"
echo "Exit status 0"
