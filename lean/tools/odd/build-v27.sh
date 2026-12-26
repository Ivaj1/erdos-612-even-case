#!/usr/bin/env bash
# From lean/. The two new data families and both paths are Lean source.
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-}" in
  '') python3 tools/odd/wide/inputs.py ;;
  --prepare|--fresh) bash tools/odd/build-v26.sh "$1" ;;
  *) echo 'Use --prepare, --fresh or no switch.' >&2;exit 2 ;;
esac
python3 tools/odd/wide/query.py --check
python3 tools/odd/chamber/check.py
build() {
  echo '$ LEAN_NUM_THREADS=1 lake build' "$@"
  lake build "$@" 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
}
# Keep the two larger reductions sequential, including on a new checkout.
if [[ -n ${1:-} ]]; then
  build Odd.ChamberNine
  build Odd.ChamberEight
  build Odd.ChamberChord
fi
build Odd.ChamberFinish
echo 'Exit status 0'
