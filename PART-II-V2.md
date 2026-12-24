# Erdős #612(ii) at fixed minimum degree

This [second-stage report](PART-II-V2.md) extends the [first report](PART-II.md). Its inventory is historical. Use the [fourth report](PART-II-V4.md) for the current results.

## Result and scope

For fixed integers $r\ge2$, $t\ge1$, put $d=t(3r-1)$ and $p=rt$. Write $D$ for the diameter and $n$ for the order. The question is whether every finite connected $K_{2r+1}$-free graph of **minimum degree exactly $d$** satisfies

$$D\le \frac{3r-1}{rd}n+O_{r,d}(1)=\frac{n}{p}+O_{r,d}(1).$$

This is the original question of [Erdős, Pach, Pollack and Tuza, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf). The conjecture with a *lower bound* on the minimum degree has different quantifiers. All declarations below are in `E612.Odd`.

| Ranks | Explicitly true $t$ | Explicitly false $t$ | Still requiring general search |
|---|---|---|---|
| 2 | all | none | none |
| 3 | 1–21 | ≥22 | none |
| 4 | 1–16 | ≥17 | none |
| 5–6 | 1–14 | ≥15 | none |
| 7 | 1–13 | ≥14 | none |
| 8–9 | 1–11 | ≥12 | none |
| 10–11 | 1–9 and 11 | 10 and ≥12 | none |
| 12 | 1–11 | ≥12 | none |
| 13–63 | 1–3 | all $t\ge10$ outside the inventory | 4–9 and the listed larger values |
| 64–383 | 1–4 | all $t\ge10$ outside the inventory | 5–9 and the listed larger values |
| 384–506 | 1–4 | 12 and ≥14 | 5–11 and 13 |
| 507–1023 | 1–5 | 12 and ≥14 | 6–11 and 13 |
| ≥1024 | 1–5 | ≥10 | 6–9 |

The exact open portion **of this computation** consists of four unbounded families $r\ge13$, $t\in\{6,7,8,9\}$, plus **45,642** other inputs. Of these, 51 have $t=4$ and $13\le r\le63$. Another 494 have $t=5$ and $13\le r\le506$. The other 45,097 have $13\le r\le1023$, $10\le t\le418$. The counts are from matching the exported Lean lists against the separate Python inventory. The characterization and the infinite ranges are theorems. The counts are a reproducible tabulation. The computation establishes neither a single transition threshold nor a complete explicit classification.

* [residual.csv](lean/tools/odd/residual.csv) groups consecutive ranks that have the same list of pending multipliers. Each entry uses inclusive ranges separated by spaces. The last row extends indefinitely.
* [coverage.csv](lean/tools/odd/coverage.csv) transposes the pending list for $10\le t\le418$. It gives the sufficient rank cutoffs for the affine construction alone, after scaling, and combined with the two-slope estimate. Other constructions can work below those cutoffs.
* [Offline calculator in Spanish](lean/tools/odd/explorar-v2.html) reproduces the explicit cases, including the two nonmonotone rows and the earlier arithmetic tests. It performs no proof checking.
* [OddFurther.lean](lean/OddFurther.lean) combines the proofs. In particular, `third`, `fourth`, `fifth`, `medium_false`, `medium_residual`, `large_false`, `large_true_range`, `mem_residual` and `large_residual` give the new ranges. The `switches` theorem from [OddClassification.lean](lean/OddClassification.lean) still applies by `agrees`.

For any admissible pair, `report r t` returns a proved Boolean verdict or `none`. The theorems `report_some` and `report_none` give its meaning and specify precisely when it stops. At $r\ge13$ the latter condition is

$$
4\le t,\quad (r<64\ \lor\ t\ge5),\quad (r<507\ \lor\ t\ge6),\quad
\neg\mathrm{high}(r,t),\quad \mathrm{test}(r,t)=\mathrm{false},\quad
(t<10\ \lor\ r<\mathrm{Stroke.threshold}(t)).
$$

Here `high` and `test` are the prior sufficient tests for failure. The last term combines the new construction, the divisibility rule below and the two-slope estimate. For example, the pending list at $r=14$ is $4$–$115$, $117$, $119$. The gaps in such lists are resolved negative cases. There is no interpolation of truth values between ranks.

The total Boolean function `improved` also handles the remaining pairs, through the finite procedure `Replace.evaluate`. It is provably equal to the previous decision function on admissible inputs. The fallback remains far too expensive for a general evaluation. [Odd/Eventual.lean](lean/Odd/Eventual.lean) proves that allowing an exceptional initial range $n<N$ makes no difference. In the reverse direction take the new constant $\max(C,N)$ and use $D+1\le n$ for connected graphs. For admissible $r,d$, `improved_original` and `improved_eventual` identify both statements with the same Boolean at $t=d/(3r-1)$. By `improved_sharp` every true case satisfies $p(D+1)\le n$ at *all* orders.

## Positive families

For three consecutive layer sizes $c,e,f$, write $c+e+f=d+w$ and let $u$ be the preceding excess. At interior steps $u,w\ge1$. The one-layer and two-layer inequalities of the earlier BFS proof give $e\le2rw$ and

$$cw+eu\le 2ruw.$$

The latter is [Grid.weighted](lean/Odd/GridStep.lean). These are used as necessary conditions only. The proof works with an integer potential on a periodic triangular grid. Its parameters are as follows, with $D_0$ denoting a normalization factor.

| $t$ | least rank used | side $N$ | cutoff $U$ | $X(c)$ | grid unit $m$ | $D_0$ | slope floor $L$ | label bound |
|---:|---:|---:|---:|---|---|---:|---:|---:|
| 3 | 16 | 37 | 8 | $111c+370$ | $27r+30$ | 4096 | 3048 | 15240 |
| 4 | 64 | 61 | 13 | $183c+1342$ | $36r+66$ | 1024 | 609 | 5481 |
| 5 | 507 | 91 | 21 | $273c+3913$ | $45r+129$ | 1024 | 645 | 10320 |

Let $H_m$ be the integer interpolation of a grid of values $P(i,j)$, affine on each triangle with vertex values $mP(i,j)$. The grid is periodic modulo $N$ in each index and satisfies $P(i,j)=P(j,N-i-j)$. Set $x=X(c)$, $y=X(e)$, $z=mN-x-y$. The residues of $x,y,z$ modulo 3 are all 1 and $3\mid m$. Thus the rotation lemma applies without an ambiguity at a cell boundary. It gives $H_m(x,y)=H_m(y,z)$, while $X(f)=z+3N(w-t)$. See [Grid.lean](lean/Odd/Grid.lean) for the rotation and discrete vertical slope lemmas.

Add to $H_m(x,y)$ the correction $3N G(\text{triangle}(x,y),\min(u,U))$. The result $Q(c,e,u)$ is nonnegative and bounded in terms of $r$ at fixed $t$. At every step the check proves

$$Q(c,e,u)+3N D_0t\le Q(e,f,w)+3N D_0w.$$

For $w<U$ the vertical displacement is at most one grid unit in absolute value, so the triangle index changes by at most two. The certificates check each possible endpoint and each intervening slope. The tests on the source cell follow by rounding the two necessary inequalities outwards and checking affine bounds in $r$ at the lower endpoint or by the sign of their leading coefficient. For $t=4$ a separate upper bound on all admissible incoming labels cuts down the repeated comparisons. That upper bound is itself checked. For $t=5$, [FiveSound](lean/Odd/FiveSound.lean) proves that, where the first cell index is positive, eligibility persists as the incoming excess increases up to the cutoff. Each source label is checked to be nonincreasing. Thus the verifier can check one proposed lower bound on the eligible excesses, excluding its immediate predecessor if necessary. It requires the trivial bound 1 when the first cell index vanishes. For $w\ge U$ the floor on $D_0$ plus the vertical slope pays for the entire correction since $(U-t)L$ equals the label bound. Summing the step inequality and bounding the sum of consecutive triples by $3n$ proves the claimed diameter bound, with the two ends accounted for in [GridBound](lean/Odd/GridBound.lean), [FourBound](lean/Odd/FourBound.lean) and [FiveBound](lean/Odd/FiveBound.lean).

The integer data are in [grid37.json](lean/tools/odd/grid37.json), [grid61.json](lean/tools/odd/grid61.json) and [grid91.json](lean/tools/odd/grid91.json). The generated proofs check rows by kernel reduction. The three missing ranks 13–15 for $t=3$ use exact, separate tables [GridSmall](lean/Odd/GridSmall.lean) with [Thirty](lean/Odd/Thirty.lean). This local adaptation raises the supported clique parameter to 30 while keeping the old proof files intact. The earlier table and Kitamura's result cover the smaller ranks.

## Counterexample families and scaling

A layer of size $a$ and cap $u>0$ is complete multipartite with $\lceil a/u\rceil$ balanced classes. Consecutive layers are completely joined. The sufficient condition $av+bu+uv\le 2ruv$ bounds the total number of classes of neighboring layers $(a,u),(b,v)$ by $2r$. The check requires the sum of three successive sizes to be at least $d$ plus the middle cap. It verifies the joins, the last layer and the end conditions needed for capping.

A stage $(u,v,w,n_i)$ repeats a triple $n_i$ times. Starting with preceding size $c$ and new size $a$, the three sizes are

$$a,\quad d+u-a-c,\quad c+v-u.$$

The caps are $u,v,w$. Update $(a,c)$ to $(a+w-v,c+v-u)$. In a stage it suffices to check affine inequalities at both ends by [Runs.segment](lean/Odd/Runs.lean). There is one extra layer of size $S$ with cap 1. The initial values are $c=S$, $a=S+\sum_i n_i(v_i-w_i)$. A period has length $\ell=1+3\sum_i n_i$ and order $M=S+\sum_i n_i(d+v_i)$. The check requires $M<p\ell$.

For fixed $t$, write $r=R+Lx+y$, $x\ge0$. Each plan takes a bounded interval of remainders starting at 0 relative to its own base $R$. Both $S$ and the $n_i$ are affine in $x,y$. [Plans](lean/Odd/Plans.lean) checks the two endpoints in $y$ and the unbounded coefficient in $x$, then proves that the consecutive plans cover one complete period of residues. This verifies the whole rank tail. The [data](lean/tools/odd/strokes.json) contain 409 batches for $10\le t\le418$, 878 plans and 10,112 stages. Each batch starts at or before 1024. The [Atlas](lean/Odd/Atlas.lean) checks every batch. For $t\ge419$ use the earlier theorem `uniform_false`.

By [Stroke.close](lean/Odd/Stroke.lean), [refute](lean/Odd/Blocks.lean) and [capped](lean/E612full.lean), for each $q\ge1$ the construction gives a connected $K_{2r+1}$-free graph with minimum degree **equal to** $d$, diameter at least $q\ell+1$ and order at most $qM+4d$. In particular $pD-n\ge q(p\ell-M)+p-4d$ tends to infinity. At $(r,t)=(1024,10)$ the parameters are $d=30710$, $\ell=5155$, $M=52787199$, with $p\ell-M=1$.

[Multiples](lean/Odd/Multiples.lean) proves for all ranks that failure at $t$ implies failure at $mt$ for every positive integer $m$. Replace each vertex by $m$ independent copies. Degree and order scale by $m$, every clique projects injectively, and distances between projected endpoints cannot exceed their lifted distances. A positive result at $mt$ would imply the bound at $t$. Equivalently, truth is closed under divisors. The fast evaluator uses $m=2,3,4$ in addition to the direct plan. For example $(384,88)$ follows from $(384,22)$ with gap 228 per scaled period. No monotonicity under arbitrary increases of $t$ is used. [The inventory check](lean/tools/odd/inventory.py) tries all proper divisors on the exported lists. No remaining multiplier has a divisor already shown false by these tests. Above rank 1023 this also follows from the fact that every remaining multiplier is below 10.

For $r\ge384$ the [two-slope estimate](lean/Odd/Middle.lean) works for $t\ge214$ by $N=\lfloor r/9\rfloor\ge42$ and $35t+456N+315\le3Nt$. The kernel checks the cutoffs for $12\le t<214$ other than 13 in `Stroke.medium_table`. Together these imply failure for $t=12$ and $t\ge14$ in this entire range of ranks. The exceptional index 13 is left undecided below rank 1024. The separate arithmetic proofs in [Remaining](lean/Odd/Remaining.lean) and [Middle](lean/Odd/Middle.lean) show that the earlier quick filters cannot settle the listed small multipliers. Failure of a sufficient condition for a counterexample does not prove the bound.

## Exact fallback

The prior [proof notes](lean/ODD-PROOF.md) describe the necessity, sufficiency and finite relaxation bound at width $W_0=d+2pd+2p$. This update proves the following reductions.

1. [Grouped](lean/Odd/Grouped.lean) partitions a boundary with fewer than $p$ vertices into at most $g=\lceil(p-1)/(2r-1)\rceil$ groups. Each group shares $d$ independent neighbors. The two added independent layers may be joined directly. Repeating the closed path pays for the exterior connector only once. This gives potential bound $B=2gd-2p$ at width $2gd$.
2. [Profiles](lean/Odd/Profiles.lean) uses one bit per unordered pair. The tag 0 denotes an inactive position. With a given cross-edge matrix, an active successor can use the incoming count truncated at $\max(1,d-\text{internal degree})$. The code type still includes redundant assignments. The lifting lemma preserves layer sizes and complete subsets, and retains enough incoming degree for every future step. Taking a maximum over covering codes transfers a potential back. This proves equivalence in both directions.
3. [Replace](lean/Odd/Replace.lean) restricts the width to $W=2d-p-1$. For sufficiency a layer of size at least $2d-p$ is represented by two independent layers of size $d$ joined completely. On the neighboring layers the proof changes the degree data and drops internal edges as needed. Two potential steps cost $2d$ and gain $2p$, which suffices for the original step. Consecutive oversized layers and the two ends are handled in `Replace.count`. For necessity embed the smaller states into the grouped ones.

The prior raw state count was $2^{W_0^2+W_0}(d+1)^{W_0}$. The new code type has $2^{W(W-1)/2}(d+1)^W$ elements. At $(13,5)$ the width drops from 25,020 to 314. Even this is enormous. The relaxation checks overflow or success at each stage and has fuel $B\cdot\#\text{codes}+1$ by [Iteration](lean/Odd/Iteration.lean). `Replace.equivalent` equates both Booleans on all admissible inputs. No restriction to multipartite layers is imposed in this test.

## Attribution

* [Stijn Cambie and Jorik Jooken, arXiv:2502.08626](https://arxiv.org/pdf/2502.08626), pp. 2–3, give the repeatable-layer approach, finite search principle and the $K_{d,d}$ replacement for large layers. Appendix B details a dynamic program for the clique-number-three setting and discusses the coloring variant. The transfer at width $2d-p-1$ above adapts their replacement to this coefficient and exact-degree criterion.
* [Kenta Kitamura, revision 66060d98](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b) proves the stronger $K_5$ estimate for arbitrary minimum degree and gives a $K_7$ counterexample for $d=800$. The earlier report identifies the reused Lean source and its license. [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) reports checks for the $K_5$ result and a bridge. This provides no review of the new results here.
* [Hangdi Chen and Yaojun Chen, arXiv:2609.03346v1](https://arxiv.org/html/2609.03346v1), Theorem 2.7, prove counterexamples for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, intersected here with $3r-1\mid d$. The following remark also announces $t\ge6r+72$ without giving details. The general assertion in part (ii) had already been disproved. The earlier branch adapts their construction in [Arc](lean/Odd/Arc.lean).

## Reproduction

The pinned Lean and Mathlib versions are v4.37.1. All integer data and the generated Lean modules are checked in. From the repository root, the following commands build and inspect the actual library theorems.

```sh
cd lean
lake exe cache get
lake build
lake env lean OddTests.lean
lake env lean OddFurtherTests.lean
lake env lean --run ExportResidual.lean 507 5
lake env lean --run ExportResidual.lean 1024 9
lake env lean --run ExportResidual.lean 1024 10
```

The last three commands return true, unevaluated and false in that order. The tests print the statements and axioms as well as checking representative inputs by kernel reduction. The previous audit remains available in [out/odd](out/odd). The new [verification records](out/odd-v2) include a build summary, the statement and axiom checks, inventory comparison, witness inspection and kernel replay against the imports. The default build used the pinned dependencies and the existing base cache on a four-core cloud environment with a 16 GiB memory limit. For a first build with reduced concurrency, use `bash tools/odd/build-v2.sh` in place of the build and test commands. Plan for a long cold build. The separate replay can also take tens of minutes.

```sh
bash tools/odd/replay-v2.sh
bash tools/odd/audit-v2.sh --node
python3 tools/odd/strokes.py 384 88
python3 tools/odd/strokes.py 1024 10 --layers
python3 tools/odd/strokes.py 13 --inventory
```

The replay script calls `lake env leanchecker --verbose` on the new modules. The optional inspection script requires Python 3.10+ and a C++17 compiler for the three small tables. Omit `--node` to skip the offline calculator test. With no pair specified, `ExportResidual.lean` outputs all 1,012 rows of the finite inventory in newline-delimited JSON. The inspection script compares these lists with a separate calculation, checks the two CSVs and regenerates the Lean data in memory. It also expands sample periods and checks their arithmetic. Without `--layers`, the witness inspector gives summary counts even when a period is too long to store. The existing `witness.py`, `explorar.html` and `OddClassification.lean` preserve the earlier snapshot. Use `strokes.py`, `explorar-v2.html` and `OddFurther.lean` for this update.

The following optional commands illustrate discovery of the triangular potentials. The search uses linear programming and rounding followed by integer checks. It used SciPy 1.17.0 and NumPy 2.3.5 here. The third grid was found at rank 512, then rechecked with its integer inequalities at 507. Solver output can vary by platform. These optimizations and all external scripts can be skipped when compiling or replaying the proofs.

```sh
python3 tools/odd/search_grid.py 3 37 8 16 4096
python3 tools/odd/search_grid.py 4 61 13 64 1024
python3 tools/odd/search_grid.py 5 91 21 512 1024 --verify-rank 507
```

The negative period search used varying sequences of caps and integer linear constraints on the starting values and slopes. The file `strokes.json` preserves the selected certificates. Reproduction starts from these data. The exploratory optimization history is unnecessary for checking them and is not included. No assertion about the optimality of any sufficient cutoff follows from the searches.
