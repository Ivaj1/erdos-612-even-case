#!/usr/bin/env bash
# From lean/. Every binary is read as data and checked by Lean proofs.
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-}" in
  '') ;;
  --resume|--prepare|--fresh|--regenerate) ;;
  *) echo 'Use --resume, --prepare, --fresh, --regenerate or no switch.' >&2;exit 2 ;;
esac
if [[ ${1:-} == --prepare || ${1:-} == --fresh ]]; then
  bash tools/odd/build-v27.sh "$1"
fi
if [[ -n ${1:-} ]]; then
  flags=()
  if [[ "$1" == --regenerate ]]; then flags+=(--check);fi
  python3 tools/odd/frost/prepare.py "${flags[@]}"
  python3 tools/odd/rime/prepare.py "${flags[@]}" 81-84 85-85 86-88 89-89 90-93 94-97 98-101 102-105 106-109 110-112 113-115
  python3 tools/odd/rime/next.py --prepare 116
  python3 tools/odd/fan/prepare.py "${flags[@]}" 208-209 210-211 212-213 214-216 217-219 220-222 223-225 226-228 229-231 232-234 235-237
fi
python3 tools/odd/fan/inputs.py
python3 tools/odd/fan/query.py --check
if [[ ${1:-} == --regenerate ]]; then exit 0;fi
echo '$ LEAN_NUM_THREADS=1 lake build Odd.FanFinish'
lake build Odd.FanFinish 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
echo 'Exit status 0'
