#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
sh reproduce5.sh
for name in Sector Payment Gate Rays Planar Separation Fringe
do
  printf '%s\n' "$name"
  lean -o "$name.olean" "$name.lean"
done
lean Audit6.lean
python3 sector.py
python3 examples6.py
python3 check_field.py compact700.json
python3 dual.py
