#!/usr/bin/env bash
# Incremental by default. Use --prepare on a clean clone or --fresh
# after editing external data. See PART-II-V24.md.
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-}" in
    '') ;;
    --fresh|--prepare) bash tools/odd/build-v23.sh --prepare ;;
    *) echo "Use --prepare or --fresh or no argument" >&2; exit 2 ;;
esac
python3 tools/odd/jump/inputs.py
python3 tools/odd/jump/obstruction.py
if [[ ${1:-} == --fresh ]]; then lake clean erdos612full; fi
echo '$ LEAN_NUM_THREADS=1 lake build Odd.JumpFinish'
lake build Odd.JumpFinish 2>&1 | awk '!/consider adding .module./{print;fflush()} /consider adding .module./{w++} END {print "Repeated import warnings",w+0}'
echo 'Exit status 0'
