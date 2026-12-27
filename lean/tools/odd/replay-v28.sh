#!/usr/bin/env bash
# Optional separate replay. The default checks the new proof interfaces.
# The --all variant also repeats the expensive concrete kernel reductions.
set -euo pipefail
export LEAN_NUM_THREADS=1
case "${1:-}" in
  '') lake env leanchecker --verbose Odd.FrostSound Odd.FrostFinish Odd.RimeEnd Odd.RimeSound Odd.RimePaths Odd.RimeFinish Odd.FanFinish ;;
  --all)
    for library in Odd/Frost*.lean Odd/Rime*.lean Odd/Next116.lean Odd/Fan*.lean; do
      name="${library%.lean}"
      lake env leanchecker --verbose "${name//\//.}"
    done ;;
  *) echo 'Use --all or no switch.' >&2;exit 2 ;;
esac
