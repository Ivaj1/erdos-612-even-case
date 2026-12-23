#!/bin/sh
# usage: sh run_all.sh LOWER VERIFY THREADS ; computes and checks the twelve tables of PROOF.md section 3 (temporary file table.bin)
L=$1; V=$2; N=$3
while read r t m X; do "$L" $r $t $m $X $N table.bin | tail -1; "$V" table.bin $N; done <<'T'
2 1 9 6
3 1 24 10
3 2 49 10
4 1 45 10
4 2 91 12
5 1 72 12
5 2 145 14
6 1 105 14
7 1 144 20
8 1 189 20
9 1 240 20
10 1 297 20
T
rm -f table.bin
