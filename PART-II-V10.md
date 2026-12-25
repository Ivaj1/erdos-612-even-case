# Erdős #612(ii) — a uniform proof for multiplier five

Astra Max generated the results and supplied the verification logs for this extension of [v9](PART-II-V9.md). **Every multiplier through five is now proved for every admissible rank.** The proofs also settle every multiplier at rank 18 and two more intervals at multipliers six and seven. Overall, 377 more pairs are proved positive. **The explicit classification is incomplete.** Four intervals containing 6,906,875 pairs remain. There is no new graph counterexample here. Part (i) is unchanged.

## Statement and coverage

For [Erdős–Pach–Pollack–Tuza, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf), let $r\ge 2$, $t\ge 1$, $d=t(3r-1)$ be integers. The property $P(r,t)$ asks for a constant $C$ such that every connected finite simple $K_{2r+1}$-free graph of order $N$, **minimum degree exactly $d$**, and diameter $D$ satisfies

$$D\le \frac{3r-1}{r}\frac{N}{d}+C=\frac{N}{rt}+C.$$

The entry point is [OddDilation](lean/OddDilation.lean). In `E612.Odd.Dilation` the theorem `five_original` states this directly at $t=5$. Theorems `original`, `explicit_original` and `explicit_eventual` give the classification off the residual set using the multiplier, a divisible degree, or a lower threshold on order, respectively. On the same domain `sharp` gives the equivalent sharp inequality $rt(D+1)\le N$. See [DilationInventory](lean/Odd/DilationInventory.lean) for `through_five`, `through_eighteen`, `verdict_some` and `verdict_none`.

[Progress.rule](lean/Odd/ExplicitRule.lean) remains necessary everywhere. The following table gives its positive set.

| Rank | Multipliers |
|---|---|
| 2 | all |
| 3 | 1–21 |
| 4 | 1–16 |
| 5–6 | 1–14 |
| 7 | 1–13 |
| 8–9, 12 | 1–11 |
| 10–11, 13–15 | 1–9 and 11 |
| 16 and above | 1–9 |

Every pair outside that table is false. Inside the table `explicit_iff` proves sufficiency except in the pending intervals below. Endpoints are included. No monotonicity in either parameter is assumed.

| $t$ | Newly proved ranks | Gained | Pending ranks | Pending count |
|---:|---|---:|---|---:|
| 5 | 18–98 | 81 | none | 0 |
| 6 | 18 and 81–133 | 54 | 19–80 | 62 |
| 7 | 18 and 279–517 | 240 | 19–278 | 260 |
| 8 | 18 | 1 | 19–462,871 | 462,853 |
| 9 | 18 | 1 | 19–6,443,718 | 6,443,700 |
| Total | | **377** | | **6,906,875** |

The [CSV](out/odd-v10/pending.csv) agrees with `pending_count`. Lean also proves `solved_count` for the set difference from v9 and `gain` for positivity on that difference. Theorem `remaining_iff` makes the remaining obligation precise. The prior exact decision procedure applies to individual inputs throughout these intervals. Its existence does not evaluate them.

## Passing from graphs to inequalities

By [Scalar.width_iff](lean/Odd/ScalarWord.lean) a failure produces a periodic word of positive widths $a_i$, positive excesses $u_i$, and the exact pivot constraints involving five widths. For a period of length $n$ we have

$$a_i+a_{i+1}+a_{i+2}=d+u_{i+1},\qquad
\sum_i a_i<rtn\ \Longleftrightarrow\ \sum_i u_i<tn.$$

The [phase identity](lean/Odd/Projection.lean) gives the equivalence of deficits. The pivot implies the closed pair inequality

$$a_i u_{i+1}+a_{i+1}u_i\le 2r u_i u_{i+1}.$$

The new positive proofs need only this consequence together with the triple equation and positivity. They pay for $t-u_{i+1}$ by a potential difference. The original periodic words are still required for a refutation. Theorem `Dilation.residual` retains the [v7](PART-II-V7.md) exact reduction on the new inventory.

## Two certificates for a whole interval of ranks

[Table.Dilate.via_table](lean/Odd/DilateProof.lean) uses a common integer scale $s$ with $r\le s\le2r$. Take the *same* prefix sums $F_i=\sum_{j<i}a_j$ for consecutive roundings and put

$$b_i=\lfloor sF_{i+1}/r\rfloor-\lfloor sF_i/r\rfloor,\qquad e_i=sF_i\bmod r.$$

Then $rb_i=sa_i+e_i-e_{i+1}$ and $b_i>0$. Write $(x,y,z)=(b_i,b_{i+1},b_{i+2})$, $u=u_i$, $w=u_{i+1}$ and $\delta=w-t$. Cancellation of the shared middle remainder gives

$$xw+yu<2suw+\max(u,w),\quad y\le2sw.$$

With $m_i=x+y+z-3st$, the triple equation yields

$$rm_i-s\delta=e_i-e_{i+3},\qquad
\min(\delta,2\delta)\le m_i\le\max(\delta,2\delta).$$

No rank occurs in these last interval bounds. The [packed verifier](lean/Odd/Dilate.lean) checks three phases of a nonnegative debt $D$ bounded by $M=2(U+1-t)$, where $U$ is the stored cap. For a phase $j$, it verifies

$$D_j(x,y,u)+2t\le D_{j+1}(y,z,w)+2w.$$

A second table $Q_j(x,y,w)$ first majorizes the incoming debts over all eligible $u$. The verifier then checks the outgoing inequality for each possible shift of the triple, so the loops over predecessor and shift need only be run separately. [DilateSound](lean/Odd/DilateSound.lean) proves soundness, including the cap and box boundaries. Excesses above $U$ are handled by zero stored debt on the incoming side and by the global bound $M$ on a large outgoing step. Summing for $(M+1)n$ steps contradicts a deficit of even one in the original period. The projected period need not equal $n$.

| $t$ | $s$ | $U$ | Certified ranks |
|---:|---:|---:|---|
| 5 | 20 | 20 | 10–20 |
| 5 | 39 | 30 | 20–39 |

[The block proof](lean/Odd/DilateBlock.lean) uses the part from 18 to 39. This overlaps v9 at the low end. At rank 18 the four multipliers 6–9 use the earlier `Table.Four` verifier directly, with caps 25, 30, 36 and 41. They use the unrounded pair test.

## Controlling both sides of a boundary

The tail for five now starts at 40, immediately after the block. The same proof handles six from 81 and seven from 279. The vertex heights come from the older [v5](PART-II-V5.md) files. The correction tables are recomputed with a common exterior price $X$ constrained by **both** crossing directions.

| $t$ | Rank from | Grid $N_0$ | $U$ | Denominator $D_0$ | Minimum rise $L$ | $h$ | $X$ | $g$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 40 | 91 | 18 | 1,024 | 645 | 4 | 3,900 | 7 |
| 6 | 81 | 172 | 24 | 2,048 | 1,118 | 7 | 10,062 | 9 |
| 7 | 279 | 193 | 26 | 2,048 | 1,228 | 7 | 11,200 | 19 |

For original widths $c,e,f$ set $m=9tr+3h$, $K=3N_0$, $x=N_0(3c+h)$, $y=N_0(3e+h)$, $z=mN_0-x-y$, $F=N_0(3f+h)$. Thus $F-z=K(w-t)$. The potential is the cyclic affine height on the triangulation plus $K$ times the price, using the interior label $G$ for $x+y<mN_0$ and $X$ outside. The transfer coefficient is $KD_0$.

For a crossing with displacement at most $m$, positivity and the congruences give a compulsory interior distance of at least $B=(3+h)N_0-1$ and $\delta=w-t\ge q=\lfloor(h+5)/3\rfloor$. In row $j=\lfloor y/m\rfloor$, let $E_j$ be the lower of the last two rises and $H_j$ the lower of the first two, repeating the sole rise for a singleton row. [ReturnBorder](lean/Odd/ReturnBorder.lean) uses the two tests

$$K G(0,l,u)\le K(X+qL)+B(E_{\lfloor l/2\rfloor}-L),$$

$$K X\le K(G(j,l,w)+\delta L)+B(H_j-L).$$

The return test only needs valid $l=0,1$ and $t+q\le w<U$. The exit test ranges over $1\le u\le U$. At a long crossing, $\delta\ge g$ and both $X\le gL$ and $(U-t)L\le X+gL$ hold. For long interior moves [ReturnReach](lean/Odd/ReturnReach.lean) keeps the destination correction and takes a lower bound over every intermediate rise for index distances through four. The long interior test below the cap is empty for seven. [ReturnStep](lean/Odd/ReturnStep.lean) also handles large excesses, stationary and reverse moves and both exterior endpoints. The resulting proofs are [ReturnT5](lean/Odd/ReturnT5Plan.lean), [ReturnT6](lean/Odd/ReturnT6Plan.lean) and [ReturnT7](lean/Odd/ReturnT7Plan.lean).

## Why the interval proof does not close the other four families

The ranks from which eight and nine are known uniformly remain the [v9 bounds](PART-II-V9.md). The two-sided proof above supplies no new charts for these multipliers. The main obstacle to replacing those bounds by a single projection argument is the loss of information on which rounded transitions can follow one another.

### A linear correction for the rounding error

At scale 36 a natural extension of the interval certificate adds a linear combination $A\delta+B m_i$ to the right of the local potential inequality. The global coefficient needed is $rA+36B>0$. [DilateLoops](lean/Odd/DilateLoops.lean) supplies eight cyclic obstructions, recorded below as triples of length, total $\delta$ and total $m$. Each even satisfies the extra test $\lceil x/u\rceil+\lceil y/w\rceil\le72$. The projection proof does not require or assume that extra test.

| $t$ | First loop | Second loop |
|---:|---|---|
| 6 | $(121,-4,-69)$ | $(139,0,42)$ |
| 7 | $(121,-7,-81)$ | $(130,10,225)$ |
| 8 | $(115,-11,-90)$ | $(160,-11,141)$ |
| 9 | $(127,-18,-75)$ | $(160,-19,159)$ |

[Table.Drift.blocked](lean/Odd/DilateLoops.lean) sums the three phase inequalities, then the edges of each loop. Even with independent potentials in the three phases these inequalities force $rA+36B\le0$ for every $18\le r\le36$. The local test allows different effective dilation ratios on successive edges.

### Remembering arbitrarily many steps in each phase

There is a stronger restriction on actual projections. [Drift.span](lean/Odd/DilateDrift.lean) telescopes the exact error $E_i=rm_i-s\delta_i$ along each residue class modulo three, giving

$$\left|\sum_{j=0}^{l-1} E_{i+3j}\right|<r.$$

[Window.Possible](lean/Odd/WindowBridge.lean) tests all these inequalities through length $k$ together with periodicity, positive excesses and the projected pair test. Projected widths may be zero if $s<r$. Here $w_i=u_{i+1}$, so the pair at positions $i+1,i+2$ uses $w_i,w_{i+1}$. The criterion asks for $A\sum\delta_i+B\sum m_i\ge0$ on every such loop. On a genuine word, use the longer period $rn$ to recover zero total error. Hence `Window.graph` proves sufficiency when $rA+sB>0$.

[Window.impossible](lean/Odd/WindowBridge.lean) rules out this criterion whenever

$$k\ge1,\quad s\ge2,\quad t\ge5,\quad r>(6k+2)st.$$

Both families in [WindowBarrier](lean/Odd/WindowBarrier.lean) have positive widths and satisfy the stronger closed pair bound. The first repeats widths $((3t-2)s,s,s)$ with excesses $(2t,2,2)$ on those positions. Its motion vanishes and its total $\delta$ equals $4-t$, forcing $A\le0$. For the second let $q=6k+2$. The [pulse construction](lean/Odd/WindowPulse.lean) uses three blocks of length $q$, each with widths differing from $st$ by at most one. The motion equals $-1$ once per block and vanishes elsewhere. Within a block the outgoing excess is $t-1$ at offsets divisible by three and $2t$ elsewhere. A phase window of length at most $k$ meeting a pulse uses only low excesses. [WindowSpan](lean/Odd/WindowSpan.lean) verifies all windows, including those crossing a seam. When $B>0$, the second loop forces $B\le-3qA$, which still implies $rA+sB\le0$.

There is also an obstruction at the small rank $(r,s,t)=(18,27,9)$. [Window.Fixed](lean/Odd/WindowFixed.lean) checks a 434-step loop with $\sum\delta=-2$ and $\sum m=-3$. Even the total error vanishes. Every individual error has absolute value less than 18, but $E_{15}+E_{18}=-18$. Theorem `not_projected` rules out any actual projection with these data. In fact `rank18_9` proves the graph statement at that rank, with minimum degree 477. None of the loops above refutes a graph statement.

## Averaging over offsets and a necessary slope

[OffsetAverage](lean/Odd/OffsetAverage.lean) permits a different coefficient on each original transition. Given $x,y,z$ in original units, start with an arbitrary $\theta\in[0,r)$ in the integers. For a width $a$ emit $\lfloor(\theta+sa)/r\rfloor$ and update the offset to $(\theta+sa)\bmod r$. Let $P_\theta(x,y,u)$ denote a label $P$ on the first two emitted widths and excess $u$. Write $\theta_1,\theta_2,\theta_3$ for the updated offsets. A sufficient test is

$$P_\theta(x,y,u)+Kt\le P_{\theta_1}(y,z,w)+Kw+L(\theta-\theta_3)$$

for all offsets, where $K>0$ and $L$ may depend on $(x,y,z,u,w)$ but must be common to their offsets. Each update permutes the offsets. The error sums to zero **on each edge**, so `Offset.graph` follows. The sum of errors on just the edges with $w=14$ in the 434-step loop is $-369$ by `Offset.separated`. Thus even that loop's exact zero total error does not give the same obstruction against edge-dependent coefficients.

One can test the summed inequality directly. For $p=\lfloor sx/r\rfloor$, $q=\lfloor s(x+y)/r\rfloor$, $a=r-(sx\bmod r)$ and $b=r-(s(x+y)\bmod r)$, let $V_{jk}=P(p+j,q+k-p-j,u)$ on terms with positive weight. Then [Offset.triangle_eq](lean/Odd/OffsetTriangle.lean) gives

$$\sum_{\theta=0}^{r-1}P_\theta(x,y,u)=
\min(a,b)V_{00}+(b-a)_+V_{10}+(a-b)_+V_{01}+(r-\max(a,b))V_{11}.$$

At most three weights are positive. Ties and exact divisibility are included. Calling this expression $T(x,y,u)$, `Offset.reduced_graph` requires $T(x,y,u)+rKt\le T(y,z,w)+rKw$ on legal original steps. This removes the loop over offsets in a local test. It does not reduce the number of original steps by itself.

There is a further constraint. For $t\ge5$, $s\ge1$, $r>st$, set $Q=3t-2$, $a=Qs$. Consider the three legal transitions with $(x,y,z,u,w)$ given by

$$
(Qr,r,r-(t-2),2t,2),\quad
(r,r,Qr-(t-2),2,2),\quad
(r,Qr,r+t,2,2t).
$$

Their endpoints differ from a cycle by the indicated shifts. The three-point evaluation yields the following **necessary** inequality by [Offset.necessary](lean/Odd/OffsetSlope.lean).

$$
\begin{aligned}
rK(t-4)\le {}& s(t-2)\big(P(s,s-1,2)-P(s,s,2)\\
 &{}+P(s,a-1,2)-P(s,a,2)\big)\\
 &{}+st\big(P(a,s+1,2t)-P(a,s,2t)\big).
\end{aligned}
$$

The right side is independent of $r$ for fixed labels and scale. Theorem `no_fixed_tail` rules out covering an entire tail with such a fixed table and positive fixed coefficient. The obstruction leaves room for a rank-dependent term such as $P_r=rH+G$ with cyclic $H$. A further test would need to control the differences of $G$ and changes of triangle when the rank varies, or use additional restrictions from the exact five-width pivot. No such certificate for all four remaining intervals is claimed.

## Reproduction and attribution

Use the pinned Lean 4.37.1 toolchain and project dependencies, a C++17 compiler and Python 3.10 or later. Follow the repository instructions for the Mathlib cache on a fresh checkout. From the root run

```sh
cd lean
bash tools/odd/build-v10.sh
bash tools/odd/audit-v10.sh
bash tools/odd/replay-v10.sh
```

The build script runs the default `lake build` and collapses repeated legacy import diagnostics. The audit regenerates the packed dilation, direct and interior correction data, checks the nine obstruction loops and the inventory in Python, compares the formula for 64,512 small offset distributions with direct sums, and runs [OddDilationTests](lean/OddDilationTests.lean). The 61 transitive axiom reports allow only `propext`, `Classical.choice` and `Quot.sound`. There are 30 kernel examples. The external generation and cross-checks do not appear as hypotheses. The final script runs `leanchecker` for the 48 new library modules. It defaults to one process. Set `JOBS` to parallelize the large data modules if memory permits.

The [logs](out/odd-v10/) come from an incremental cloud build with a populated dependency cache, four cores and 16 GiB. The large proofs were built in groups before the default build. The replay log combines batches with the same module list as the script. A complete fresh replay of earlier checkpoints is outside this audit.

The finite-word approach builds on [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626), including repeatable layers and finite search. The rank-two result is due to [Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b). The [Formal Conjectures discussion](https://github.com/google-deepmind/formal-conjectures/pull/7142) describes an independent check and bridge. [Chen–Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) gives earlier negative results for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, here intersected with multiples of $3r-1$. See [v6](PART-II-V6.md), [v7](PART-II-V7.md) and [v8](PART-II-V8.md) for the earlier contributions and references. This report makes no priority claim.
