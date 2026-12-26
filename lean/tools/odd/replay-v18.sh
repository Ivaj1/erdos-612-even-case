#!/usr/bin/env bash
# From lean/, after build-v18.sh. Replay the v18 library modules only.
set -euo pipefail
export LEAN_NUM_THREADS=1
modules=()
for f in Odd/Strip[A-Z]*.lean; do
    path=${f%.lean}
    modules+=("${path//\//.}")
done
modules+=(OddStrip)
echo "lake env leanchecker --verbose ${modules[*]}"
lake env leanchecker --verbose "${modules[@]}"
echo "Exit status 0"
