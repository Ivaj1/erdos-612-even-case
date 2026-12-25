# Erdős #612(ii) — width words, local charges and changes of rank

This report extends [v5](PART-II-V5.md) and the [cycle appendix](PART-II-CYCLES.md). The new Lean results are under `E612.Odd`. Astra Max generated them and supplied the verification logs. No human review or priority is claimed.

**The explicit classification is still incomplete.** The new results are a scalar necessary and sufficient test, a quadratic state bound at fixed multiplier, a local estimate for each graph, lower bounds on witness lengths and an exact method for transporting a fixed excess sequence to another rank. They do not decide an additional pair from the [v5 inventory](PART-II-V5.md).

## Statement and scope

Fix integers $r\ge2$, $t\ge1$ and $d=t(3r-1)$. The assertion in part (ii) of the [original paper, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) is that all connected finite simple $K_{2r+1}$-free graphs on $N$ vertices with minimum degree **exactly** $d$ have diameter

$$D\le\frac{3r-1}{rd}N+O_{r,d}(1)=\frac N{rt}+O_{r,d}(1).$$

[OddScalar.lean](lean/OddScalar.lean) connects the algorithm to this assertion, both for all orders (`Scalar.degree`) and for all sufficiently large orders (`Scalar.eventual`). The constant may depend on the fixed parameters. By `Scalar.sharp` an affirmative answer is also equivalent to $rt(D+1)\le N$ for every such graph. The graph construction in v5 enforcing exact degree is used in the direction from a negative word to counterexamples.

The necessary formula `Progress.rule` is sufficient off the five intervals below. The prediction at every remaining input is true, with no presumption of monotonicity. At $r\ge17$ the prediction is precisely $t\le9$. At smaller ranks the exceptions are listed in [v5](PART-II-V5.md) and in [progress.csv](lean/tools/odd/progress.csv). In particular the answer changes from false at 10 to true at 11 in rows 10, 11, 13, 14 and 15.

| $t$ | Unresolved ranks | Pairs | Necessary outer excess | Minimum length at last rank if $3\mid n$ | Minimum length at last rank if $3\nmid n$ |
|---|---|---:|---:|---:|---:|
| 5 | 17–127 | 111 | 8 | 60 | 80 |
| 6 | 17–139 | 123 | 9 | 63 | 85 |
| 7 | 17–756 | 740 | 11 | 333 | 442 |
| 8 | 17–948,167 | 948,151 | 12 | 406,359 | 541,810 |
| 9 | 17–12,633,106 | 12,633,090 | 14 | 5,329,593 | 7,106,123 |

There are **13,582,215** unevaluated inputs. The last two columns give lower bounds, without any claim of attainability. Here $n$ denotes the number of layers in a cyclic word. The cutoff for the outer excess applies across each entire interval.

## One integer per layer

Read subscripts modulo $n>0$. The only supplied data are the positive widths $a_i$. Reconstruct

$$u_i=a_{i-1}+a_i+a_{i+1}-d,\qquad m_i=\left\lceil a_i/u_i\right\rceil.$$

Require $u_i>0$, $m_i\le2r$, and at every position

$$a_i+[a_{i-1}-(2r-m_i)u_{i-1}]_+
        +[a_{i+1}-(2r-m_i)u_{i+1}]_+\le m_i u_i.$$

The last inequality uses just five successive widths. The claim fails if and only if such a word exists with $\sum a_i<rtn$, equivalently $\sum u_i<tn$. A witness can be chosen with $a_i\le2d$ and length at most the state count below. No bound on the period is needed to verify a particular counterexample.

* [ScalarPivot](lean/Odd/ScalarPivot.lean) and [ScalarWord](lean/Odd/ScalarWord.lean) count the occupied colours of an actual legal centre and sum the missed-vertex budgets after replacing the supplied caps by the actual excesses. A maximal-clique pivot gives four inequalities for the centre alone, the centre with either neighbour, and the three layers together.
* [Contacts](lean/Odd/Contacts.lean) proves that the last occupied class suffices. The reverse implication invokes the v5 realisation theorem through `Scalar.Word.refute`. Two separate pair checks could miss a simultaneous conflict. With $r=2,t=2$ the period $(1,2,10)$ has excesses $(3,3,3)$. The two demands on the width 10 each fit separately into its last class, but their sum is 3 and the room is only 2.
* [WidthCheck](lean/Odd/WidthCheck.lean) takes a positive period length and reads the widths in low-to-high fixed-width binary lanes. [WidthExamples](lean/Odd/WidthExamples.lean) rechecks all 74 v5 ribbons, 31,778 layers, using only their widths. The old colours, excesses and special endpoint conditions are discarded. These are regression tests of the new theorem, with no new negative inputs inferred.

## A finite graph of quadratic size at fixed multiplier

In [TwoLoads](lean/Odd/TwoLoads.lean) and [CompactLoads](lean/Odd/CompactLoads.lean) the previous layer contributes a base amount and an increment of at most $6t$. The two relevant tests are opposite the last full and last occupied slot of the current layer. This gives a first compression to $(2d+1)(d+1)^2(6t+1)$ states. [ShortCircuit](lean/Odd/ShortCircuit.lean) erases nonprofitable loops, and [LoadCircuit](lean/Odd/LoadCircuit.lean) recovers true adjacent letters around a closed walk. This supplies the scalar-word equivalence used next.

For a further reduction put $Q=\lfloor(d-1)/(r-1)\rfloor$. Mark a layer if and only if $a_i>r u_i$, so it uses more than half the colours. Then $u_i\le Q$ because $a_i\le d+u_i$. The pair bound $a_i/u_i+a_{i+1}/u_{i+1}\le2r$ forbids consecutive marked layers. A mark stores $u_i$ and the allowance $s$ for the left neighbour, where $0\le s<u_i$. Its right allowance is $m_i u_i-a_i-s$.

A state stores two widths and either no mark or one mark with its side. When appending a width, the actual excess at the central layer is known. If the centre is unmarked, any unmarked neighbour contributes zero to its contact inequality. Its marked neighbours supply their caps. A marked centre must have the actual cap printed on its mark. Its left and right allowances are enforced by the preceding and following transitions. The transitions agree on the shared width and mark. This is why both sides must respect a single split even though they are tested at different times.

The exact number of states, including unused encodings, is

$$S=(2d+1)^2\left(1+2\sum_{q=1}^Q q\right)=(2d+1)^2(1+Q(Q+1)),\qquad Q\le5t.$$

[Mark](lean/Odd/Mark.lean), [MarkWord](lean/Odd/MarkWord.lean) and [MarkGraph](lean/Odd/MarkGraph.lean) give the encoding and decoding proofs. [LoopTest](lean/Odd/LoopTest.lean) and [MarkTest](lean/Odd/MarkTest.lean) prove the length bound, correctness and identity of the answer with the earlier algorithm. `Scalar.solve` retains the explicit results and uses `Mark.evaluate` only on the residual inputs. Quadratic refers to the state count in the **numerical** degree. The generic relaxation still scans state pairs and stores finite tables. For example $S=352\,292\,711\,159\,511\,811\,693$ at the last unresolved rank for $t=9$. The full fallback was not run there.

## A correction term on the original graph

For a diametral starting vertex take the actual $D+1$ widths of the distance layers in cyclic order. Closing the list increases the excess of each endpoint by the newly visible width. The old pivot is at least 1, so its added budget covers the new demand. [Wrap](lean/Odd/Wrap.lean) and [GraphTally](lean/Odd/GraphTally.lean) prove this without identifying the endpoints, postulating new edges in the original graph, or assuming colourability of that graph.

For $r\ge17$ and $5\le t\le9$ let $U=\lfloor(3t-1)/2\rfloor$. Count once each pair $(i+1,i+2)$ satisfying

$$2(a_{i+1}+a_{i+2})<d,\qquad \max(u_i,u_{i+3})>U.$$

Write $H$ for the count, including wraparound. Then `Scalar.counted` and `Scalar.residual` give

$$D+1\le\frac N{rt}+\frac{H}{r+1},\qquad 3H\le D+1.$$

Thus $H\le r+1$ gives $D\le N/(rt)$, and a uniform bound on $H$ within a family gives the conjectured estimate there. This argument leaves open the case of unbounded $H$. Independently, `Scalar.individual` proves $(3r+2)rt(D+1)\le(3r+3)N$ for every admissible $r,t$.

Here is the charging argument. For a word of length $n$, set $z_i=r-a_i/u_i$ and $w_i=2(a_i+a_{i+1})-d$. Adjacent gaps satisfy $z_i+z_{i+1}\ge0$. The identity in [BalancedCycle](lean/Odd/BalancedCycle.lean) is

$$2(r+1)(3r-1)\left(\sum_i a_i-rtn\right)
=\sum_i 2u_i z_i^2+\sum_i w_i(z_i+z_{i+1}).$$

It follows by expanding squares and using $w_{i-1}+w_i=2(a_i+u_i)$. [LightPairs](lean/Odd/LightPairs.lean) uses integrality to show that some pair in a negative word even satisfies $2(a_i+a_{i+1})+2<d$. The pair witnessing this stronger inequality need not be the one counted by $H$.

Allocate half the square at each vertex to each incident edge. A light edge has $w_i<0$. Group it with its two neighbours. Triple sums greater than $d$ make these groups disjoint. Every ungrouped edge contributes nonnegatively. For a light pair of widths $x,y$ write $2Ub=d-2(x+y)$. On its left flank let $p,g$ be the excess and gap at $x$, and $P,-h$ those at the preceding layer. If $P\le U$, the outside width obeys $P(r+h)>U(r+b)$, giving $b<h\le g<r$. Write $c$ for the weight of the outside edge. Then $c\ge2Ub$, and [PeakAlgebra](lean/Odd/PeakAlgebra.lean) proves

$$P h^2+c(g-h)+2p g^2-2Ub g\ge (2p-U-1)b^2$$

for $1\le U\le16$. One first uses $2Ph\ge U(b+h)$, then completes squares in $h-b$. If both flanks have outside excesses at most $U$, their inside excesses $p,q$ satisfy $p+q>U$ by comparing $x+y$ with $U(r-b)$. Integrality makes the sum nonnegative. See [Tripod](lean/Odd/Tripod.lean) and [Peak](lean/Odd/Peak.lean). Each remaining group costs at worst $2rd$, since both gaps are at most $r$. [Tally](lean/Odd/Tally.lean) sums these bounds. In particular any failing periodic word requires at least one counted event. `Scalar.no_small_caps` excludes all words whose excesses are bounded by $U$.

## How long must a counterexample period be?

The drift $a_{i+3}-a_i=u_{i+2}-u_{i+1}$ controls motion along each orbit. For $n=3s$ every phase of $u$ has sum $s+B$, where a negative word would have $0\le B<s(t-1)$. Each width can drop by at most $B$ along its phase. A tangent inequality for the reciprocal, summed over the orbit of a pair, gives $a_i+a_{i+1}<2rt+2B$. Apply this to the two neighbours of a light pair from `Scalar.Word.light`. When $3\nmid n$ the step by 3 visits the entire cycle, so one can instead compare a large width directly to the mean. The resulting necessary inequalities are

$$rt+19\le3t+8(n/3)(t-1)\quad(3\mid n),\qquad
rt+9\le t+2n(t-1)\quad(3\nmid n).$$

See [Orbit](lean/Odd/Orbit.lean), [Excursion](lean/Odd/Excursion.lean) and [ShortRanks](lean/Odd/ShortRanks.lean). [Necessary](lean/Odd/Necessary.lean) combines both length bounds and the outer-excess condition with the scalar test. In particular `Scalar.search_iff` is sufficient as well as necessary.

## Changing the rank exactly

Repeat the reference word three times if necessary. Its period is now divisible by 3. Keep the excess sequence $u$ and change the rank to $s$, with $K=2s$, $d'=t(3s-1)$. Fix any periodic candidate pivot counts $m_i$ at the centres. In the Lean source `m i` refers to the centre $i+1$ of the triple starting at $i$. Below $m_i$ refers to the centre $i$.

Write $B_i(v)=m_i u_i+(K-m_i)v$. Require $m_i\le K$ and $d'+u_i\le B_i(u_{i-1}+u_{i+1})$. Using the prescribed triple sums, the remaining pivot conditions are precisely the following bounds on individual new widths $a'_j$.

$$\max(1,\ d'+u_{j-1}-B_{j-1}(u_{j-2}),\ d'+u_{j+1}-B_{j+1}(u_{j+2}))
\le a'_j\le m_j u_j.$$

By the drift identity $a'_j-a_j$ is constant on each of three phases, and the three shifts sum to $d'-d$. Subtract $a_j$ from each interval and intersect within each phase. There is a solution exactly when all three intersections are nonempty and $d'-d$ lies between the sum of their lower endpoints and the sum of their upper endpoints. These are integer intervals. A failure at fixed pivots can be certified by a local constraint, two positions in one phase, or three extremal positions. Computing the extrema needs only a scan of the word.

[PhaseBox](lean/Odd/PhaseBox.lean), [PhaseRule](lean/Odd/PhaseRule.lean) and [Projection](lean/Odd/Projection.lean) prove both directions. A successful transport preserves strict failure because $\sum u_i<tn$ is independent of rank. [Interpolation](lean/Odd/Interpolation.lean) proves a consequence for two feasible ranks with the same excess sequence and a common period divisible by three, assuming strict failure at one endpoint. At an intermediate integer rank, if the corresponding convex combination of the two pivot vectors is integral, there are integer widths at that rank. No divisibility condition on the interpolated widths is needed. The real interpolation first satisfies scaled interval bounds, then the three-phase argument gives an integer point.

At the **first** failing rank of a residual column no choice of pivots can pass this test at any smaller admissible rank or in the proved positive tail. `Scalar.induction_step` proves the equivalence given the earlier positive cases. `Scalar.remaining` gives the universal equivalence between the proposed classification and the absence of these obstructed candidates. This leaves a genuine quantifier over pivot choices and over candidate words.

## Limits of the methods tested

[NoDescent](lean/Odd/NoDescent.lean) gives five explicit obstacles to a rank induction preserving every excess sequence. Each two-period word $(x,y)$ is feasible at the indicated rank and its excesses alternate $(p,q)$. The same excess sequence cannot occur at rank $r-1$ for **any** period or choice of widths.

| $t$ | $r$ | $(x,y)$ | $(p,q)$ | $x+y-2rt$ |
|---:|---:|---|---|---:|
| 5 | 113 | 560, 573 | 16, 3 | 3 |
| 6 | 17 | 98, 108 | 14, 4 | 2 |
| 7 | 33 | 228, 235 | 12, 5 | 1 |
| 8 | 21 | 158, 185 | 32, 5 | 7 |
| 9 | 17 | 147, 162 | 21, 6 | 3 |

The first six new widths would have even-position sum $3(x-t)$ and odd-position sum $3(y-t)$. The sum of the pair bounds on the three disjoint pairs contradicts $(x-t)q+(y-t)p>2(r-1)pq$. All five original words have **positive** surplus. An induction exploiting strict failure is still possible. Neither this observation nor the interpolation theorem licenses a monotonicity assumption.

Other approaches were exploratory.

* The v5 chart obstructions explain why adjusting just the old displacement budgets or masks has little room. No finer mesh was used in these proofs. Low-degree polynomial potentials on ordered, normalized triples were tested against sampled six-step constraints. For example the degree-11 fit on triples of denominator 324 failed to provide a positive margin at 8 and 9. A degree-6 fit at 5 had a positive sampled margin, without a proof between samples or for discrete transitions. These floating point trials are inconclusive.
* [motif.cpp](lean/tools/odd/motif.cpp) looks for actual negative words near the 74 old examples. It first checks each original at radius zero. For a source $(r_0,t_0)$ it then tries $r=\max(17,r_0)$ at $t=9,8$, with each width independently within 4 of the nearest integer to $a_i rt/(r_0t_0)$. It tests all five-width transitions in each band. Min-plus relaxation at the seam of each period stabilised in one or two passes in the 148 trials. No new negative word was found. The [experiment](out/odd-v6/experiment.csv) is reproducible and external to the proof. It does not decide those ranks.
* The quadratic graph and the three-phase projection are different ways to search. The former is finite but large, the latter eliminates the widths for chosen excesses and pivots but leaves exponentially many words as the period grows. Neither yields an explicit classification over the missing intervals. A proof still needs to preclude the obstructed **negative** words or exhibit one and revise the formula.

## Provenance

The construction and its prior context are described in [v5](PART-II-V5.md) and the [earlier proof notes](lean/ODD-PROOF.md). [Cambie and Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) discuss repeatable layers and finite search. [Kenta Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b) proved the $K_5$ bound and supplied a $K_7$ counterexample. [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) reports a separate build and bridge. [Hangdi Chen and Yaojun Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) supply counterexamples for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, restricted here to multiples of $3r-1$. No priority or external acceptance is asserted.

## Reproduction

The pinned toolchain is Lean 4.37.1. From the repository root run

```bash
cd lean
lake exe cache get
bash tools/odd/build-v6.sh
bash tools/odd/audit-v6.sh
bash tools/odd/replay-v6.sh
```

The build script calls the default `lake build` with one Lean thread and counts the repeated legacy import warning instead of printing it millions of times. The audit runs the scalar data reconstruction and `lake env lean OddScalarTests.lean`. The replay script calls `lake env leanchecker --verbose` for the 32 new library modules using their imported environments. The [build log](out/odd-v6/build.txt), [inspection](out/odd-v6/audit.txt) and [replay](out/odd-v6/replay.txt) are included. There are 140 transitive axiom reports and 21 kernel examples. No dependencies outside `propext`, `Classical.choice` and `Quot.sound` occurred. This was an incremental build with the earlier objects cached.

To regenerate the width-only Lean input explicitly, use `python3 tools/odd/scalar.py --write`. For the optional C++17 search run `bash tools/odd/motif-v6.sh > /tmp/experiment.csv` and compare with `../out/odd-v6/experiment.csv`. Neither Python nor the C++ program is invoked by the kernel.
