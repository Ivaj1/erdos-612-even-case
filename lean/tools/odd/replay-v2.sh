#!/usr/bin/env bash
# Run from lean/ after lake build. Check exactly the new library modules.
set -euo pipefail
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose Odd.Stroke Odd.Runs Odd.Plans Odd.Atlas Odd.Grouped Odd.Profiles
lake env leanchecker --verbose Odd.Grid Odd.GridCheck Odd.GridData Odd.Thirty Odd.GridSmall
for n in 0 1 2; do
    lake env leanchecker --verbose "Odd.FourPart$n"
    lake env leanchecker --verbose "Odd.FivePart$n"
done
lake env leanchecker --verbose Odd.GridSound Odd.GridStep Odd.GridBound Odd.Remaining Odd.Middle \
    Odd.FourCheck Odd.FourData Odd.FourTable Odd.FourSound Odd.FourStep Odd.FourBound \
    Odd.FiveCheck Odd.FiveData Odd.FiveTable Odd.FiveSound Odd.FiveStep Odd.FiveBound \
    Odd.Replace Odd.Eventual Odd.Multiples OddFurther
