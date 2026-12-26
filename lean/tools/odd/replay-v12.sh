#!/usr/bin/env bash
# Run in lean/ after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay(){
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
    echo 'Exit status 0'
}
if [[ ${1:-} != --small ]];then
    for module in Odd.CreditR{19T8,19T9,31T6,23T7} Odd.CreditR{20,21,22,23}T{8,9}; do
        replay "$module"
    done
fi
replay Odd.Credit{,Load,Grid,Sound,Proof,Cases} Odd.Reserve{Edge,Line,Claim,Test}
replay Odd.ReserveBarrier Odd.ReservePlans Odd.CreditInventory OddCredit
