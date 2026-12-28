#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
sh reproduce4.sh
for name in Center Core Moving Flanks Exteriors
do
  printf '%s\n' "$name"
  lean -o "$name.olean" "$name.lean"
done
lean Audit5.lean
python3 moving.py
python3 junction.py
