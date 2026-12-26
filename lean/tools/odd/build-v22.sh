#!/usr/bin/env bash
# Run in lean/. Use --fresh after changing witnesses in a previously built tree.
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-}" in ''|--fresh|--prepare) ;; *) echo "Use --prepare or --fresh or no argument" >&2; exit 2 ;; esac
for source in weave/prepare atlas/credit beam/compact anchor/prepare slab/prepare slab/small; do
    echo "python3 tools/odd/$source.py"
    python3 "tools/odd/$source.py"
done
python3 tools/odd/slab/inputs.py
if [[ ${1:-} == --prepare ]]; then exit 0; fi
if [[ ${1:-} == --fresh ]]; then
    # Delete only this project's generated build outputs. Retain the dependency cache.
    lake clean erdos612full
fi
echo '$ LEAN_NUM_THREADS=1 lake build OddSlab Odd.SlabLeaders'
lake build OddSlab Odd.SlabLeaders 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
echo 'Exit status 0'
