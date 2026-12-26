#!/usr/bin/env bash
# Run from lean/. Serial builds, no fetched data or opaque proof oracles.
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-}" in
  '') ;;
  --resume) python3 tools/odd/wide/prepare.py ;;
  --prepare|--fresh)
    bash tools/odd/build-v23.sh --prepare
    python3 tools/odd/tile/prepare.py 199 202
    python3 tools/odd/wide/prepare.py ;;
  *) echo 'Use --resume, --prepare, --fresh or no switch.' >&2;exit 2 ;;
esac
python3 tools/odd/wide/inputs.py
python3 tools/odd/wide/groups.py
python3 tools/odd/wide/walks.py
if [[ ${1:-} == --fresh ]]; then lake clean erdos612full; fi
build() {
  echo '$ LEAN_NUM_THREADS=1 lake build' "$1"
  lake build "$1" 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
}
if [[ ${1:-} == --prepare || ${1:-} == --fresh ]]; then
  build Odd.TileFinish
fi
if [[ -n ${1:-} ]]; then
  for module in WideWords WideRun2052 WideBlock205 Radial9 Radial8 RadialRegions RadialLocal; do
    build "Odd.$module"
  done
fi
build Odd.WideFinish
echo 'Exit status 0'
