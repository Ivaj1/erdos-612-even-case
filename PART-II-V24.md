# Erdős 612(ii) · interval prices and exact obstructions

Based on v23, commit `cf3e1e745a083f340c134c948b85f91aab9ebe5a`. All earlier sources, part (i), the [evidence table](out/odd-v23/intervals.csv), the [query](lean/tools/odd/gully/query.py), and the [input manifest](lean/tools/odd/gully/binary-inputs.csv) are unchanged.

**The numerical classification has no unknown entries. The proposed formula still needs 448 affirmative cases in Lean.** Within the original 6,906,875 v10 positions, 6,906,427 are kernel proofs and 448 have external integer evidence. No new graph case is counted from an obstruction, a reduction or a profile.

| Multiplier | Ranks inclusive | Count | Existing external evidence |
|---|---|---:|---|
| 8 | 46–85 | 40 | C11 |
| 9 | 42–192 | 151 | C11 |
| 9 | 199–455 | 257 | 66 price blocks, last ending at 458 |

The [v23 rule](PART-II-V23.md) includes the nonmonotone cases at 10 and 11. The [v24 top-level theorem](lean/Odd/JumpFinish.lean) `E612.Odd.Jump.original_reduction` states the global biconditional itself **on the left of another equivalence**. Its right side consists of three unproved existence statements. The left side uses $r\ge2$, $t\ge1$, $d=t(3r-1)$, a connected $K_{2r+1}$-free finite simple graph and minimum degree **equal** to $d$. The order cutoff and the additive constant occur inside the quantifiers on $r,t,d$ and outside those on the graph. The coefficient is $(3r-1)n/(rd)$. The existing `eventual_iff` removes the order cutoff.

## The 191 smaller pairs

The following conditional search method applies to all three intervals.

* [JumpFrame](lean/Odd/JumpFrame.lean) proves `Jump.price_iff_all` at every admissible rank. It avoids the lower bounds in `Port.Band` by allowing a larger alphabet. Each letter consists of a width at most $2d$ and an excess at most $6d$. A state consists of two adjacent letters. Successors must agree on the shared letter and pass the six-layer frame test. A closed deficit walk through these states gives a single word with the required equations, contacts and strictly subcritical mass. Hence a positive graph statement supplies a price by finite difference constraints. In the other direction the old `Port.sufficient` telescopes. This construction supports the necessity proof. Its large state space is not intended for direct enumeration.
* [JumpHull](lean/Odd/JumpHull.lean) translates each width by $(H-r)t$ for a common reference rank $H$. A label for a cut can depend on the rank, both translated widths and both excesses. Each label supplies a plane $c+kr+ux+vy$. For consecutive cuts with labels $i,j$ the residual is
  $$c_i+Ht-c_j+(k_i-k_j)r+u_i x+(v_i-u_j-1)y-v_j z.$$
  Project all active transitions with this label pair onto $(r,x,y,z)$. Different excess triples may now share one test. The projection is finite and may have holes. A corner is exposed by a linear functional with ties broken by a second one. To maximize a residual first maximize that linear functional, then maximize squared length among the ties. Taking the scalar product with the resulting point breaks the remaining ties strictly. Thus checking corners is sufficient and necessary for that model. The proof requires coverage of the **actual** projection, including seams. Sampling a box does not establish it.
* `vertices_all` proves the exact equivalence for unrestricted labels, since one may give each rank and ordered pair its own label and recover arbitrary prices. This converse supplies no bound on how few labels suffice. A compact decomposition, together with an independently checked covering argument for its cells, is still missing. In particular the existence of a short list of corners was not used as an axiom.

## Three restrictions on candidate prices

All the following negative results concern classes of certificates. The rank may change inside an obstruction. These walks do not refute the diameter bound.

1. [JumpWalk](lean/Odd/JumpWalk.lean) rules out **any** common price in the centred coordinates of `Port.Common`. The [search](lean/tools/odd/jump/path.cpp) starts with two equal letters and proposes moves with excesses $(p,q,1)$. If the two centred widths are $a,b$, append $c=p-t-a-b$, $d'=a+q-p$, $e=b+1-q$ and continue at $d',e$. The search retains one predecessor per state, so failure to find a walk proves nothing. [walk.py](lean/tools/odd/jump/walk.py) independently checks all contacts. The kernel evaluates `Port.obstruction` and applies the reversed walk as well. The witnesses use 140 steps on 46–55 for $t=8$, 131 on 42–50 for $t=9$ and 614 on 199–248 for $t=9$. Centred masses are respectively $-1,-1,-18$. Restriction to subintervals gives `Jump.no_common`.
2. [JumpBalance](lean/Odd/JumpBalance.lean) and [JumpRanks](lean/Odd/JumpRanks.lean) strengthen this for $t=9$. Even
   $$P_r(a,b)=P(a,b)+r B(a_2,b_2)$$
   fails, with unrestricted base price and arbitrary slope for each ordered pair of excesses. Use the same two centred walks with new rank assignments on 42–56 and 199–279. Each step contributes $r$ times the antisymmetric slope of the entering pair minus $r$ times that of the leaving pair. Lean checks every rank and verifies that the integer coefficients cancel separately for every pair. The resulting theorem is `Jump.no_excess_slope`. We found no such obstruction for $t=8$ in the paths tested. There is no conclusion about slopes depending on the widths.
3. [JumpDual](lean/Odd/JumpDual.lean) tests an entirely different price on the two outer cuts of a five-width window. At resolution $k=1,2,3,4$ the triangular lattice spacing is $(r-5/3)/k$ for eight and $(r-13/7)/k$ for nine. The side index $T$ is $12k$ or $14k$. For $i>j$ the absolute node height is bounded by the spacing times $(T-i-j)_+/8$, also clipped by the spacing times $(27k-2i-j)_+/16$ for nine. Extend by antisymmetry, use zero outside the triangle and interpolate linearly on the halves split by the descending diagonal. Normalized node values are shared across ranks. No gradient constraint is imposed here.

   The necessary jump for this particular price scheme is
   $$r(G(R,z)-G(x,L))\le r(p+q+w-3t)+t-q.$$
   Every test uses the exact signed fee, positive widths, the two selected cuts and all three contacts in a realizable six-layer frame. The kernel applies `Port.realize` to every witness. It checks the nonnegative integer multipliers and pays for every residual node coefficient by its absolute value. If $b$ is the combined right side and $e$ the sum of absolute residuals, $b<-e$ is contradictory. The [1,718 weighted rows](lean/tools/odd/jump/weights.csv) were proposed with a numerical LP and rounded. Three ingredients suffice for checking them, namely the stored rows, integer arithmetic and the generic soundness theorem. [JumpWitness](lean/Odd/JumpWitness.lean) supplies all 12 concrete exclusions for `Jump.no_mesh`. They do not exclude finer grids, changed supports or state-dependent triangulations.

## The 66 blocks

[JumpSlope](lean/Odd/JumpSlope.lean) works for $193\le a\le b$. It generalizes the displacement estimate to three rates $A,B,C$ in hundredths. With $m=\min((q-p)_+,(q-w)_+)$ the bound on 100 times the price change is
$$A((p-q)_++(w-q)_+)+B((q-p)_++(q-w)_+-2m)+Cm.$$
If this is at most 100 times $p+q+w-27-(q-9)_+/a$, the whole triple is paid. A tighter choice requires the corresponding bounds on the actual price. They cannot be assumed for an arbitrary old price.

Reflection sends $G$ to $(G(x,z)-G(z,x))/2$. It preserves all three rate constraints, the size bound and payment. The proof interchanges $p,w$ and $x,z$, checks both guards and uses the symmetric reach. The coverage test retains $p\ge w$, and $x\le z$ on ties. It first covers every active point on the retained side by `Edges.mem` and `Covers.bound`, then reflects the inequality when necessary. It never assumes the lexicographic tie-breaking rule for leaders is reflection invariant. Finally `leaders_iff` applies. `some_half_iff` permits the old rates as a fallback and proves equivalence of existence with the original block test. `Jump.of_mixed` combines these 66 sufficient conditions with the two smaller interval conditions.

The [integer study](out/odd-v24/study.csv) regenerated and checked prices one block at a time. The rates $(51,12,8)$ succeeded on 64 blocks. The price on 211–213 used $(53,15,12)$ and 208–210 retained $(85,43,23)$. These are choices, with no optimality assertion. All 672,216,173 supported price positions were distributed over the separate runs. The verifier used 3,689,408,603 direct payment comparisons in addition to its other tests. The [row census](out/odd-v24/half.csv) counts intervals analytically, independently of price generation.

| Quantity | v23 | Adjusted rates | Rates and reflection |
|---|---:|---:|---:|
| Projected triples | 203,559 | 38,783 | 20,981 |
| Padded lanes | 513,906,735,622 | 153,531,762,076 | 43,900,742,186 |
| Nonempty active rows | 60,485,824 | 20,416,185 | 5,803,761 |
| Active columns | 9,122,512,652 | 3,745,942,951 | 1,873,439,400 |

[tiles.py](lean/tools/odd/jump/tiles.py) doubles the price denominator when forming the antisymmetric average. It scales all fees and tilt selectors accordingly. The reader decomposes each range of increments into aligned powers of two in the **actual** source or destination row coordinates. The resulting dictionary keys are single adjusted increments or ordered pairs of exact child IDs. The reader separately recomputes both extrema directly on every query. [Samples](out/odd-v24/tiles.csv) include the fallback block and the largest one.

| Block | Active rows | Cut words | Shared nodes incl. empty | Further joins to assemble queries |
|---|---:|---:|---:|---:|
| 199–201 | 54,331 | 1,144,786 | 1,069,714 | 1,452,181 |
| 208–210 | 167,293 | 1,791,768 | 2,343,695 | 3,209,829 |
| 453–458 | 125,713 | 6,645,916 | 3,630,266 | 6,615,014 |

At 199–201 the old cache had 10,652,899 nodes and 4,982,565 words. Both the proposed price and the domain changed. The new node count excludes the further joins, the proofs that references use the correct increments and the proof of coverage of the geometry. The diagnostic still scans the selected columns. It does not evaluate a block in the kernel.

## How to reproduce

Start with the complete v23 tree plus this patch or the v24 checkout. Use pinned Lean 4.37.1, the locked Mathlib, Python 3.10+ with assertions enabled, Bash and a C++17 compiler. No optimizer is needed. From the project root on a fresh machine run

~~~sh
cd lean
lake exe cache get
bash tools/odd/build-v24.sh --prepare
bash tools/odd/audit-v24.sh
bash tools/odd/replay-v24.sh
~~~

The build entry point is `LEAN_NUM_THREADS=1 lake build Odd.JumpFinish`. Plain `lake build` omits this target. Without options the script checks existing inputs and builds incrementally. `--prepare` invokes v23 preparation and then builds. As in [v23](PART-II-V23.md), Lake does not track external binary changes. Move stale generated groups aside, restore tracked inputs, and use `--fresh` to regenerate, check SHA-256 and invalidate this project's compiled outputs before building. Run large historical jobs sequentially on memory-limited systems. The [scanner](lean/tools/odd/jump/inputs.py) checked that this target has exactly the 68 previous direct inputs, totaling 1,247,756,138 bytes. The same two reserve inputs are used upstream. All generated binaries are reproducible with the existing procedures. No additional binary archive is needed. The new source witnesses are in Git. Keep the [v23 extraction manifest](lean/tools/odd/gully/extraction.json) for the optional archives.

The following additional experiments are external and optional. Run in `lean/` and keep the indicated output files intact when comparing.

~~~sh
python3 tools/odd/jump/study.py
python3 tools/odd/jump/half.py
python3 tools/odd/jump/tiles.py > /tmp/jump-tiles.csv
cmp /tmp/jump-tiles.csv ../out/odd-v24/tiles.csv
python3 tools/odd/jump/resources.py
python3 tools/odd/gully/query.py --check
~~~

The [build](out/odd-v24/build.txt), [axiom audit](out/odd-v24/audit.txt), [kernel replay](out/odd-v24/replay.txt) and [profiles](out/odd-v24/profile.txt) are incremental cloud records. The new modules were checked in stages. The replay of the final root followed the addition of the two balanced-path modules. No fresh full historical rebuild was run.

## Cost and next decision

The environment has 4 CPU cores of quota, 16 GiB of RAM and a nearly full 32 GiB filesystem. The previous two small C11 module builds took 300 and 414 seconds. Replays took 233.293 and 239.972 seconds and peaked at 9,613,124 KiB for one child. The outstanding C11 payload in the old layout would total 43,391,016,399 bytes and one file alone reaches 637,923,504 bytes. Keeping all original C11 files and the dense block arrays simultaneously costs about 46.08 GB **before** the toolchain, caches or proof objects. Streaming smaller groups is necessary on this machine.

The [resource script](lean/tools/odd/jump/resources.py) scales the two small timings by counts of external checks. This crude model gives about 166 hours to compile and 98 hours to replay C11 alone. Scaling the v23 stripe experiment by padded lanes gives about 50 and 153 hours for direct block checks, or 4 and 13 hours for the new census **if** a comparable packed implementation is possible. These figures are sensitivity estimates. They are neither measured run times for the outstanding cases nor guarantees. The current C11 encoding exceeds its width limit in 118 of the 191 small cases. The v23 packed implementation requires $b\le205$, exceeded in 64 blocks. The new counts do not remove these implementation limits.

For the next experiment, fit the six-layer models on the actual admissible domain with width-dependent slopes and splits at changes of contact count. Use the two balanced paths as mandatory regression constraints. Certify coverage by proving a bound on every exposed corner, including those introduced by changing labels. For the large blocks, first implement batched verification of references and joins at 199–201, where the new census is smallest. Each reference must establish equality with the corresponding adjusted increments, and each row must account for its last column. A dictionary of unverified IDs would leave exactly the gap this work is intended to close.
