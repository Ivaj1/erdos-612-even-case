#!/usr/bin/env bash
# Exploratory checks only. From lean/, with NumPy and SciPy installed.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 tools/odd/check_adapt.py
for args in '5 15 28' '8 32 22' '9 36 21'; do
    echo "closed $args"
    python3 tools/odd/adapt.py $args 3600
done
echo 'tail 9 36 6'
python3 tools/odd/adapt.py 9 36 6 3600 --mode tail
