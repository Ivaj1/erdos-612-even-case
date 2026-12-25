# Erdős #612(ii) — averaging over a hexagon

Astra Max generated the results and supplied the verification logs for this extension of [v7, 3bd07f9](https://github.com/Ivaj1/erdos-612-even-case/commit/3bd07f96743ae9c80c5614882f79fbdd8fc28a51). No human review or priority is claimed. Part (i), the v7 proof and all earlier data are unchanged. For earlier results and attribution see [v7](PART-II-V7.md), [v6](PART-II-V6.md) and [v5](PART-II-V5.md). In particular the finite-word route builds on the repeatable layers of Cambie–Jooken. The results for rank two and the earlier large-degree counterexamples are prior work.

**The explicit classification is incomplete.** We prove 4,523,790 additional positive cases, using five individual tables and two uniform arguments. The count of unevaluated inputs falls from 13,582,215 to 9,058,425. No monotonicity in rank or degree is used.

## Graph statement and inventory

The [original problem of Erdős, Pach, Pollack and Tuza, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) fixes integers $r\ge 2$, $t\ge 1$ and $d=t(3r-1)$. Let $P(r,t)$ say there exists a constant $C$ such that **every** connected finite simple $K_{2r+1}$-free graph of order $N$, diameter $D$ and minimum degree **equal to** $d$ satisfies

$$D\le \frac{3r-1}{r}\frac{N}{d}+C=\frac{N}{rt}+C.$$

The entry point is [OddHex](lean/OddHex.lean), namespace `E612.Odd.Hex`. Theorem `original` states this explicitly. Theorems `explicit_original` and `explicit_eventual` take the admissible degree directly and also cover the usual asymptotic formulation. Theorem `sharp` gives the equivalent bound $rt(D+1)\le N$ on the settled inputs.

[Progress.rule](lean/Odd/ExplicitRule.lean) is necessary everywhere. The following table gives its entire positive set. By [Hex.explicit_iff](lean/Odd/HexInventory.lean) it is also sufficient outside the residual intervals.

| Rank | Multipliers in the rule |
|---|---|
| 2 | all |
| 3 | 1–21 |
| 4 | 1–16 |
| 5–6 | 1–14 |
| 7 | 1–13 |
| 8–9, 12 | 1–11 |
| 10–11, 13–15 | 1–9 and 11 |
| 16 and above | 1–9 |

In particular rank 17 is now fully classified. For every $r\ge8\,424\,353$, the answer is true exactly for $t\le9$. All new positives and their count are covered by `gain` and `solved_count`.

| $t$ | Newly confirmed ranks among the v7 unknowns | Still unevaluated, inclusive | Count remaining |
|---|---|---|---:|
| 5 | 17 | 18–127 | 110 |
| 6 | 17 | 18–139 | 122 |
| 7 | 17 | 18–756 | 739 |
| 8 | 17 and 633,137–948,167 | 18–633,136 | 633,119 |
| 9 | 17 and 8,424,353–12,633,106 | 18–8,424,352 | 8,424,335 |
| Total | 4,523,790 | | **9,058,425** |

[CSV](out/odd-v8/pending.csv). Theorem `remaining_iff` reduces the full formula precisely to positivity on this set. The theorem `residual` retains the v7 restrictions on any failure. Function `Hex.verdict r t` returns an optional answer, with `none` exactly for the [inventory](lean/Odd/HexInventory.lean). The exact v6 algorithm still exists for individual inputs. Its existence does not establish those missing positives.

## The interface with integer words

By [Scalar.width_iff](lean/Odd/ScalarWord.lean), failure is equivalent to a periodic positive integer word of widths $a_i$ and excesses $u_i$, subject to the exact pivot constraints. By [Phase.deficit](lean/Odd/Projection.lean), failure requires $\sum u_i<tn$ over a period of length $n$. For each step, write $(c,e,f)=(a_i,a_{i+1},a_{i+2})$ and $(u,w)=(u_i,u_{i+1})$. We use only

$$c+e+f=d+w,\qquad cw+eu\le2ruw,\qquad e\le2rw.$$

[Hex.relax](lean/Odd/HexClaim.lean) obtains the pair inequality from the exact word, including wraparound. The reverse implication is unnecessary. Indeed, a solution of the relaxed inequalities alone need not give a graph. All the large-rank proofs establish the stronger statement `no_deficit` for periodic pairs. A potential increasing by at least $K'(t-w)$ for a fixed $K'>0$ suffices by telescoping.

### Integer scan

The [C++ scan](lean/tools/odd/pair_scan.cpp) maintains nonnegative integer debt $V(c,e,u)$ nonincreasing in $u$, bounded by $U+1-t$, and zero for $u>U$. The required inequality is $V(c,e,u)+t\le V(e,f,w)+w$. For $w>U$ it is automatic. For $w\le U$, scan $c,e>0$, $c+e<d+w$, $e\le 2rw$. The previous triple requires $c+e<d+u$. For $e<2rw$ the smallest eligible previous excess is

$$\max\left(1,c+e+1-d,\left\lceil\frac{cw}{2rw-e}\right\rceil\right).$$

For $e=2rw$ no positive $c$ is possible. The scan conservatively uses the zero sentinel there. [Hex.Scan.sound](lean/Odd/HexScan.lean) proves sufficiency of these finite checks with the tail bound. The C++ queue proposes a table and a separate loop scans it. The first exploratory cap $U=t+\lceil4r/3\rceil+3$ exhausted the debt allowance in 39 of 155 runs. With $+15$ all passed, including $t=9$, $17\le r\le75$ and $5\le t\le8$, $17\le r\le40$. The [scan CSV](out/odd-v8/pair-scan.csv) lists 6,346,719,968 final comparisons. The external results alone settle no graph claims.

For $r=17$ we recomputed the potentials with $U=18,25,30,35,39$ respectively. The generator [seventeen.py](lean/tools/odd/seventeen.py) serializes them in the existing format. Each table passes the kernel's [Table.Four](lean/Odd/DirectCheck.lean) verifier, which uses the additional clique constraints. These proofs suffice independently of the scan code. The other 150 exploratory successes remain in the inventory.

## What the sector LP tests

Ivaj supplied the exploratory adaptive LP fragment and the idea of antisymmetry across medians, attributed to Claude. [adapt.py](lean/tools/odd/adapt.py) reconstructs it with SciPy HiGHS and rational geometry. Its plane $x+y+z=3t$ is the normalized zero-displacement limit of a layer triple. The sector is $0\le z\le x\le y$. Setting the scalar potential $P$ to zero on $x=y$ and $x=z$ makes the alternating extension single valued. The other side $z=0$ is an outer edge. For affine $P$ with derivatives $(a,b)$ on a cell, the three oriented derivatives are $(b,-a,a-b)$. Cyclic substitution changes the derivatives to $(b-a,-a)$, rotating this triple. A swap of the first two coordinates together with negation gives $(-b,-a)$, swapping the first two components. On a median the zero trace also gives a zero tangential derivative. The two affine pieces reflected across that edge agree there.

For each admitted pair the code tests $A_j(w)-A_i(u)\le L_j(w)$, with $L_j(w)=(w-t)(1-S_j)-\kappa\mathbf{1}_{w\ne t}$. Reversal requires replacing $A$ by $L-A$ at each endpoint. The original inequality is exactly the one needed on the reversed edge. A suffix minimum restores nondecreasing labels because eligibility is upward closed in the predecessor. These algebraic statements, the alternating extension, and counterexamples to free changes of additive label constants are in [HexSector](lean/Odd/HexSector.lean). The LP's artificial numerical box bounds are solver settings and need not be invariant under this operation.

The closed test $x/u+y/w\le2$ holds somewhere in a triangle iff its affine minimum on the vertices is at most two. The regression $t=8$, $(u,w)=(12,6)$ gives $2,3,4$ at the initial vertices. The old strict cutoff picked 13. When $2w-y=0$, equality is legal exactly if $x=0$. Tangencies are retained and can trigger edge bisection. In `--mode tail`, index $U$ represents any value at least $U$. A single infinite endpoint drops its own contribution, both infinite endpoints are always admitted, and $1-S_j\ge0$ makes the cost nondecreasing above $U$. This is conservative. In default mode the LP has a finite cutoff. Saving uses a non-pickled NPZ snapshot of the vertices, triangles and vector from the same solve.

Even an exact nonnegative local margin would still require handling the movement by $(w-t)/r$ at finite rank. The LP allows independent additive constants on different cells. They cancel inside a cell and can jump at a crossing. Symmetry of $P$ does not control this jump. The [exploratory runs](out/odd-v8/mesh.txt) on 533, 407 and 284 triangles ended with $\kappa$ approximately $-0.04921,-0.19731,-1.00855$ for $t=5,8,9$ respectively. These are finite optimization results, with neither infeasibility of all meshes nor an integer counterexample implied.

## The uniform proof

### Averaging domain

We retain the v5 charts and all their integer masks. There is no new LP or numerical assumption in the proof. In the notation of [v5](PART-II-V5.md), put $N_0=2848$, $K=3N_0=8544$, $L=33423$, $H=131071$, $B=(36-t)L$. The rise $S$ already includes 65536 and lies in $[L,H]$. Write $C=C_w$ for the existing transfer credit. A plan chooses a radius $J$, offset $h$, starting rank and bias $\beta$. Put $R=N_0 J$. Sum over **all** integer triples

$$a+b+g=0,\qquad |a|,|b|,|g|\le R.$$

[HexDomain](lean/Odd/HexDomain.lean) proves cyclic invariance and the exact cardinality $A=3R^2+3R+1$. For each fixed $b$, the $g$ values form an interval of $n=2R+1-|b|$ consecutive integers. Translated coordinates have the form $Kc+N_0h+3a$. The step of three keeps each coordinate congruent to one modulo three, away from grid lines. [HexShift](lean/Odd/HexShift.lean) checks the closed single and joint masks by comparing the first excluded multiple at the starting rank and the coefficient at infinity. In particular $aw+bu\le R\max(u,w)$ follows from the zero sum. The displacement bound keeps the source triple positive. The potential at $(c,e,u)$ is the sum over the hexagon of the v5 interpolated height plus $K$ times the correction at the translated state.

### One row

Set $\Delta=w-t$, $k=N_0|\Delta|$, and $s=1$ if $\Delta\ge0$, $s=-1$ otherwise. Order the row in direction $s$. In the rotated chart, $y$ is fixed and the source's third coordinate $z_i$ increases by $3s$ per index. The target uses $z_{i+k}=z_i+K\Delta$. For $w<36$ the whole row has $k\le n$. Let $A_i$ be the incoming correction and $B_i$ the outgoing correction evaluated at the unshifted $z_i$. The table inequality pays $A_i-B_i+C\le\Delta S_i$. The actual step uses $B_{i+k}$. Write

$$F_i=\operatorname{height}(y,z_i)+65536z_i,\quad
I_i=s\,\operatorname{idx}(y,z_i),\quad
Q_i=F_i+3(H-L)I_i.$$

[HexGrid](lean/Odd/HexGrid.lean) bounds the difference between the starting slope and a three-unit increment. The index $I_i$ is nondecreasing, and $I_{n+j}-I_j\le2$ since the span of $n$ ticks is shorter than a grid unit. Thus
$K(A_i-B_i+C)\le k(Q_{i+1}-Q_i)$.
The price of reverting to $F$ over all the $k$-step differences is at most $6k(H-L)$.

Put $Y=0$ for forward steps and $Y=|\Delta|L+C$ for backward steps, $X=B-Y$ and $l=3sL$. At the two ends, for $0\le i<k$, [HexLocal](lean/Odd/HexLocal.lean) and [HexCombine](lean/Odd/HexCombine.lean) give

$$K(A_i-X)\le\min(0,k(Q_{i+1}-Q_i-l)),\qquad
K(Y-B_{n+i})\le\min(0,k(Q_{n+i+1}-Q_{n+i}-l)).$$

In the backward case the first estimate uses the source transfer and the bound $B_i\le B$. The second uses the outgoing cell's own test with incoming cap 36 and the nonnegative incoming label. This is why charging only the lower slope works even for a backward step.

The identity
$\sum_{i<n}(Q_{i+k}-Q_i)=\sum_{j<k}(Q_{n+j}-Q_j)$
allows us to bound the two ends by summing those estimates. The middle labels cancel after reindexing. [HexRow.debt_slide](lean/Odd/HexRow.lean), in namespace `E612.Odd.Hex`, proves

$$\sum_{i<n}\big[K(A_i-B_{i+k}+C)-(F_{i+k}-F_i)\big]
\le k\big[K(X-Y+C)-kl+6(H-L)\big]=:E_w.$$

The case $k=0$ is included. For $w\ge36$ the global rise floor pays the whole incoming label since $(w-t)L\ge B$. No finite truncation is imposed on actual graph excesses.

### Summing and checking the constants

There are $2R+1$ rows. [HexAverage](lean/Odd/HexAverage.lean) uses

$$(2R+1)E_w\le AKC_w+\beta(w-t)\qquad(1\le w<36).$$

The telescoping scale is $K\cdot65536A+\beta>0$. [HexClaim](lean/Odd/HexClaim.lean) sums this on a periodic word. [HexPlans](lean/Odd/HexPlans.lean) instantiates the result by kernel reduction.

| $t$ | $J$ | $h$ | $\beta$ | First rank |
|---|---:|---:|---:|---:|
| 8 | 2498 | 7576 | 26010992607656237184 | 633137 |
| 9 | 22286 | 66937 | 206692164655260233184 | 8424353 |

[HexLimits](lean/Odd/HexLimits.lean) proves matching lower bounds **for this mechanism**. For 8, combine the two fee inequalities with $w=7,10$ to eliminate the bias. For 9, use $w=8,15$. The estimate $2A\le(2R+1)(3R+2)$ already forces the displayed radii. The offset constraint and the first excluded multiples 6907 for $(29,1)$ and 12249 for $(29,2)$ then force the starting ranks. The radius, offset and bias alone cannot be tuned further under these hypotheses.

### A failed route to uniformity at small ranks

One might translate each width at rank 17 by $t$ and then use the very same pair potential at rank 18. This preserves the triple identity. With $j=0$ or $1$ and $d=53t$, test positivity of the three widths after subtracting $jt$, the preceding feasibility $c+e+jt<d+u$, and
$(c-jt)w+(e-jt)u\le2(18-j)uw$.
A common potential would have to pay every transition in the union, even if the rank is changed between steps. [HexMix](lean/Odd/HexMix.lean) exhibits cycles of length 85 at $t=8$ and 228 at $t=9$ with $\sum(t-w)$ respectively 3 and 15. The kernel checks both lists, including closure, and proves the impossibility of this common real potential. These obstructions use the relaxed pair system with switching, and give no graph counterexample. A proof distinguishing ranks or using stronger compatibility conditions remains possible.

## Reproduction

The default target includes `OddHex`. From `lean/`, with the pinned Lean toolchain and dependencies, run

```sh
bash tools/odd/build-v8.sh
bash tools/odd/audit-v8.sh
bash tools/odd/replay-v8.sh
```

The build script runs `LEAN_NUM_THREADS=1 lake build` and collapses repeated legacy-import warnings. The audit regenerates the five sources byte for byte using C++17 and Python 3, checks the parameters and inventory independently, then runs [OddHexTests](lean/OddHexTests.lean). Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Replay checks all 20 new library modules in two invocations. See the [build](out/odd-v8/build.txt), [axiom and example audit](out/odd-v8/audit.txt) and [replay](out/odd-v8/replay.txt) logs. The existing dependencies were cached. This was an incremental build.

Optional explorations from the same directory use C++17 and Python 3 with NumPy and SciPy. The recorded environment used NumPy 2.3.5 and SciPy 1.17.0. Solver-dependent trajectories can vary.

```sh
python3 tools/odd/pair_scan.py --jobs 3 --check
bash tools/odd/explore-v8.sh
timeout 100 python3 tools/odd/adapt.py 5 15 30 60
```

The last command uses a soft time budget and stops before a further refinement when the last solve suggests there is too little time. The fixed-iteration exploration is the reproducible comparator for the recorded trajectories. Add `--save /tmp/sector.npz` to retain a matched last solved mesh and solution. The exploratory tools need no credentials or remote service.
