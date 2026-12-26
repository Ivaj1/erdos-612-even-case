#!/usr/bin/env bash
# Run from lean/. No switch for checked incremental work.
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-}" in
    '') ;;
    --fresh|--prepare)
        bash tools/odd/build-v23.sh --prepare
        python3 tools/odd/tile/prepare.py 199 202 ;;
    *) echo "Use --prepare or --fresh or no argument" >&2; exit 2 ;;
esac
python3 tools/odd/tile/groups.py 199 202
python3 tools/odd/tile/inputs.py
if [[ ${1:-} == --fresh ]]; then lake clean erdos612full; fi
build() {
    echo '$ LEAN_NUM_THREADS=1 lake build' "$1"
    lake build "$1" 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
}
# Sequence independent branches on low-memory machines.
if [[ -n ${1:-} ]]; then
    for name in TileCode TileRun1992 TileCover TileRates TileBlock199 TileBlock202 TileProbes; do
        build "Odd.$name"
    done
fi
build Odd.TileFinish
build Odd.TileRays
echo 'Exit status 0'
