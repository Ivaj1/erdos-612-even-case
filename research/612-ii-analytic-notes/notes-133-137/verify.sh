#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1 LEAN_NUM_THREADS=1 LC_ALL=C
unset PYTHONOPTIMIZE PYTHONPATH
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
lean --version | grep 'version 4.37.1,'
for note in "${@:-133 134 135 136 137}"; do
 for n in $note; do
  case $n in 133|134|135|136|137) ;; *) exit 2;; esac
  (
    cd "$n"
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    export LEAN_PATH="$tmp"
    a=$((n+7))
    set -- $(sed -n 's/^for name in //p' reproduce"$a".sh) Audit"$a"
    if [ "$n" = 133 ]; then set -- Crossing "$@"; fi
    test "$#" -eq "$(ls *.lean | wc -l)"
    for mod do
      lean -j1 -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/output"
      case "$mod" in Crossing) diff -u cross140.txt "$tmp/output";; Audit*) diff -u audit"$a".txt "$tmp/output";; *) test ! -s "$tmp/output";; esac
    done
    (cd "$tmp"; leanchecker --verbose "$@")
    if [ "$a" = 144 ]; then python3 sweep144.py > "$tmp/ex"; else : > "$tmp/ex"; fi
    python3 controls"$a".py >> "$tmp/ex"
    diff -u examples"$a".txt "$tmp/ex"
    echo "$n all checks matched"
  )
 done
done
