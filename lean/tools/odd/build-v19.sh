#!/usr/bin/env bash
# From lean/. Use one Lake job at a time for the reductions.
set -euo pipefail
export LEAN_NUM_THREADS=1
echo '$ python3 tools/odd/weave/prepare.py'
python3 tools/odd/weave/prepare.py
echo '$ python3 tools/odd/atlas/credit.py'
python3 tools/odd/atlas/credit.py
echo '$ LEAN_NUM_THREADS=1 lake build OddAtlas'
lake build OddAtlas 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
echo 'Exit status 0'
