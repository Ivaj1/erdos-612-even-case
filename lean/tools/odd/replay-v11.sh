#!/usr/bin/env bash
# Run after the default build. --small excludes the two data modules.
set -euo pipefail
export LEAN_NUM_THREADS=1
replay(){
    echo "lake env leanchecker --verbose $*"
    lake env leanchecker --verbose "$@"
    echo 'Exit status 0'
}
if [[ ${1:-} != --small ]];then
    replay Odd.BandT7
    replay Odd.BandT6
fi
replay Odd.Band Odd.BandSound Odd.BandProof Odd.BandCases Odd.Catalog
replay Odd.Link{Row,Edge,Line,Claim,Plans,Test,Intervals}
replay Odd.CatalogInventory OddCatalog
