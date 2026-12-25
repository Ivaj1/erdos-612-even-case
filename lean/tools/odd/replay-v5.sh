#!/usr/bin/env bash
# Replay every new imported module since c928c6c. Run from lean/ after the build.
set -euo pipefail
export LEAN_NUM_THREADS=1
check_modules() {
    lake env leanchecker --verbose "$@"
}
check_modules Odd.Palette{Local,Arithmetic,Letters,BFS,Build,Degree,Exact,Test}
check_modules Odd.Ribbon Odd.Ribbon{10,11,12,13,Table}
check_modules Odd.Larger Odd.DirectCheck Odd.FourLoad
for n in SixteenT{5..9} Exceptional{13,14,15} Upper FourDirect{16,25,31,36}; do
    check_modules "Odd.$n"
done
check_modules Odd.HalfMotion Odd.HalfBound Odd.HalfEdge Odd.HalfReach
for file in Odd/HalfT*.lean Odd/JointT{8,9}Part*.lean; do
    mod=${file%.lean}
    check_modules "${mod//\//.}"
done
check_modules Odd.Joint{Core,Test,Tile,Tree,Fees,Global,Cross,Shift,Step,Average,Bound,Bridge}
check_modules Odd.JointT{8,9}{Vertices,Table} Odd.JointEight Odd.JointNine Odd.JointLimits
check_modules Odd.ExplicitRule OddProgress
