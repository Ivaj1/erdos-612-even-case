# Two local obstructions for the displacement certificates

This appendix to [v5](PART-II-V5.md) leaves the graph classification and its 13,582,215 pending inputs unchanged. The lower bounds concern certificate methods under the stated assumptions. They provide no graph counterexamples.

## What can be varied

[JointCycles](lean/Odd/JointCycles.lean) uses the two actual packed height functions from v5. It allows every unit triangle of orientation 1 to choose three new integer correction functions independently. It drops their bounds, the positive credit in each transfer inequality, the tests for incoming cap 36 and all requirements on the other orientation. The masks are recomputed directly at infinity and at the proposed starting rank. This removes the restriction of keeping the old masks from `JointLimits`.

For $t,J,h,r$ denoting the multiplier, radius, shift and starting rank, a threshold $n$ is included for parameters $b,z,v$ when at least one inequality holds

$$3tn\le5696b,\qquad (9tr+3h)n\le17088rb+2848hz+8544Jv.$$

On the directed side from $i$ to $j$ test the single threshold $j$ with $(b,z,v)=(q,1,1)$ and the pair threshold $iq+jp+\min(p,q)$ with $(b,z,v)=(pq,p+q,\max(p,q))$. If both are included, require

$$f(p)-g(q)\le(q-t) S_j.$$

The formal bridge `local_of_verified` derives this weaker system from the v5 certificate hypotheses. Theorems `at8` and `at9` instantiate it at the certified ranks.

## Three-edge cycles

At $t=9$ the triangle $(112,407,2327)$ has cyclic slopes $(68433,45872,82303)$, read from the actual vertex data by the kernel. The excess sequence $(2,8,15)$ gives three directed tests. All single thresholds and the first two pair thresholds already hold at infinity. If the $(15,2)$ threshold 6336 is included, summation cancels all three unknown charges. The resulting condition is impossible since

$$7\cdot68433+45872-6\cdot82303=31085>0.$$

At $t=8$ use $(239,347,2260)$ with slopes $(61918,59670,75020)$ and excesses $(3,4,15)$. The second pair $(4,15)$ must exclude threshold 14249 since

$$5\cdot61918+4\cdot59670-7\cdot75020=23130>0.$$

Retain the v5 crossing-loss and credit inequalities `funded` with an arbitrary integer bias, and require $h>3(J+35-t)$. Then `flexible9` and `flexible8` give the middle column below. These necessary ranks need not be attainable.

| $t$ | Necessary starting rank with recomputed tests and fixed heights | Certified starting rank in v5 | Maximum possible decrease from this change |
|---|---:|---:|---:|
| 9 | 12,560,692 | 12,633,107 | 72,415 |
| 8 | 939,162 | 948,168 | 9,006 |

Even for a replacement height function, crossing below the middle column requires at least one corresponding slope change of 2,221 at 9 or 1,446 at 8. The exact directions are in `stable9` and `stable8`. The cancellation argument alone proves these necessary conditions.

A separate obstruction is the span test $8544(2J+36)<9tr+3h$. Keep the same funding inequalities and impose $h\le3(J+26)+1$ at 9 or $h\le3(J+31)+1$ at 8. Independently of all heights, `width9` and `width8` require $r\ge7,051,518$ and $r\ge892,614$ respectively. Lowering the starting ranks by orders of magnitude will require changing the averaging or one of these assumptions.

## Reproduce

After the v5 build, run the following with the same Lean 4.37.1 toolchain. The appendix is an optional module. It does not change the default targets.

```bash
cd lean
export LEAN_NUM_THREADS=1
lake --log-level=error build Odd.JointCycles
lake env lean JointCyclesTests.lean
lake env leanchecker --verbose Odd.JointCycles
```

Astra Max’s [build](out/odd-cycles/build.txt), [inspection](out/odd-cycles/inspection.txt) and [kernel replay](out/odd-cycles/replay.txt) are included. The inspection contains five examples and 17 transitive axiom reports. All dependencies lie in the standard set of `propext`, `Classical.choice` and `Quot.sound`. This appendix has no independent external review.
