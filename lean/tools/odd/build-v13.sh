#!/usr/bin/env bash
# Default Lake entry point. Collapse only the repeated legacy import warning.
set -euo pipefail
export LEAN_NUM_THREADS=1
echo '$ LEAN_NUM_THREADS=1 lake build'
lake build 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
echo 'Exit status 0'
