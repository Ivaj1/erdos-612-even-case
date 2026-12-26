#!/usr/bin/env bash
# Run in lean/. Avoid overlapping large reductions in a low-memory environment.
set -euo pipefail
export LEAN_NUM_THREADS=1
echo '$ python3 tools/odd/weave/prepare.py'
python3 tools/odd/weave/prepare.py
echo '$ python3 tools/odd/weave/parts.py'
python3 tools/odd/weave/parts.py
build(){
    echo '$ LEAN_NUM_THREADS=1 lake build' "$@"
    lake build "$@" 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
}
build
build OddWeave
echo 'Exit status 0'
