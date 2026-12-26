#!/usr/bin/env bash
# Replay the new modules only, after building OddAnchor.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay() {
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
}
case "${1:-all}" in data|credit|bridge|scan|all) ;; *) echo "Use data, credit, bridge, scan or all" >&2; exit 2 ;; esac
if [[ ${1:-all} =~ ^(credit|all)$ ]]; then
    for r in {33..35}; do replay Odd.AnchorC${r}T{8,9}; done
    for r in {36..40}; do replay Odd.AnchorC${r}T8; done
    replay Odd.AnchorBox
    replay Odd.AnchorC37T9
    replay Odd.AnchorC41T8
    replay Odd.AnchorC36T9
fi
if [[ ${1:-all} =~ ^(data|all)$ ]]; then
    replay Odd.AnchorRidge{12..15}
    replay Odd.AnchorRidge{8..11}
    replay Odd.AnchorRidge{4..7}
    replay Odd.AnchorRidge{0..3}
fi
if [[ ${1:-all} =~ ^(bridge|all)$ ]]; then
    replay Odd.AnchorPay Odd.AnchorBudget Odd.AnchorCycle Odd.AnchorMove Odd.AnchorRidgeSpec Odd.AnchorRidge Odd.AnchorCertified Odd.AnchorLow Odd.AnchorQuery OddAnchor
fi
if [[ ${1:-all} =~ ^(scan|all)$ ]]; then
    replay Odd.AnchorScan Odd.AnchorDemo
fi
echo 'Exit status 0'
