#!/usr/bin/env bash
# Run from lean/ on Linux. Serialize heavy checks by default.
set -euo pipefail
export LEAN_NUM_THREADS=1
for source in weave/prepare atlas/credit beam/compact; do
    echo "python3 tools/odd/$source.py"
    python3 "tools/odd/$source.py"
done
echo '$ LEAN_NUM_THREADS=1 lake build OddBeam'
lake build OddBeam 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
echo 'Exit status 0'
