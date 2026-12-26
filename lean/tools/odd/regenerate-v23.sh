#!/usr/bin/env bash
# Run after build-v23.sh --prepare. Default to the new witnesses.
set -euo pipefail
case ${1:-} in
    --all) bash tools/odd/regenerate-v22.sh ;;
    '') ;;
    *) echo 'Use --all or no argument' >&2; exit 2 ;;
esac
python3 tools/odd/gully/prepare.py --check
python3 tools/odd/gully/small.py --check
python3 tools/odd/gully/inputs.py
