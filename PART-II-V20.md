# Erdős 612(ii) · v20

Parent [v19](PART-II-V19.md) at `4d22e9fbacb5a6e115d38a2d65d09793dc5e2f2f`. This checkpoint changes only work on part (ii). It has had no independent review.

**Lean now proves 1,094 more positive pairs.** Two uniform proofs cover 1,076 of them. Eighteen individual C11 witnesses cover the rest. The explicit table still has **573 positive answers supported only by external integer checks**. There are zero unknown answers at the combined level of evidence. A kernel proof of the complete explicit formula is still open.

## Statement and results

For fixed integers $r\ge2$, $t\ge1$ put $d=t(3r-1)$. The [original question, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) asks for a constant $C$ such that all finite connected simple $K_{2r+1}$-free graphs with minimum degree **equal to** $d$ satisfy

$$
\operatorname{diam}(G) \le \frac{3r-1}{r}\frac{|V(G)|}{d}+C .
$$

The constant is uniform over the graphs at a fixed pair. [Claim](lean/Odd/States.lean) uses these quantifiers. [Eventual](lean/Odd/Eventual.lean) allows $|V(G)|\ge N$ and uses the single fraction $(3r-1)/(rd)$. Its equivalence follows by absorbing smaller orders into the constant. The lower-bound variant of the degree assumption is outside the scope here.

The following rule combines the two evidence levels. All negative cases have unconditional Lean proofs inherited via `Progress.necessary_rule`. [The tests](lean/OddBeamTests.lean) prove the equivalence of these disjoint rows with `Progress.rule`.

| Rank $r$ | Positive multipliers $t$ |
|---|---|
| 2 | all |
| 3 | $t\le21$ |
| 4 | $t\le16$ |
| 5, 6 | $t\le14$ |
| 7 | $t\le13$ |
| 8, 9, 12 | $t\le11$ |
| 10, 11, 13, 14, 15 | $t\le9$ or $t=11$ |
| at least 16 | $t\le9$ |

The [entry point](lean/OddBeam.lean) uses namespace `E612.Odd.Beam`.

* `original` and `asymptotic` prove the explicit formula outside the two strips below. `complete_initial` covers every multiplier for $2\le r\le32$. `complete_tail` and `tail_eventual` prove the exact equivalence with $t\le9$ for all $r\ge550$. `other_columns` covers every rank at every $t\notin\{8,9\}$.
* `finite_reduction` is an unconditional equivalence between the full explicit formula and precisely the two strips of positive graph statements. `finite_test` expresses that remaining work as one Boolean equality. Its proof does **not** evaluate the equality.
* `admissible` gives a total algorithmic biconditional directly for $r\ge2$, $d\ge2$, $3r-1\mid d$. The quotient is positive and multiplying it by $3r-1$ gives $d$. For the 573 outstanding positions `evaluate` invokes the exact finite algorithm `Scalar.solve`. This algorithmic theorem leaves the same explicit evaluations outstanding.
* `conditional_eventual` gives the full explicit biconditional subject to `Pending`. The latter requires 216 individual witnesses and 83 grids. `reduced_pending` proves that the new half-grid tests are equivalent to the grid requirements. Neither the tape manifests nor the external checks are premises silently imported by Lean.

| $t$ | New kernel positions | C11 external | Lattice external |
|---|---|---|---|
| 8 | 24–32 and 89–114 | 33–88 (56) | none |
| 9 | 24–32 and 550–1599 | 33–192 (160) | 193–549 (357) |

The two outstanding strips are $t=8$, $33\le r\le88$ and $t=9$, $33\le r\le549$. [BeamQuery](lean/Odd/BeamQuery.lean) proves their sizes, the evidence lookup and coverage of **6,906,302 of the 6,906,875** historical positions. [The offline page](out/odd-v20/consulta.html), [current intervals](out/odd-v20/intervals.csv) and [catalog](out/odd-v20/catalog.json) preserve the earlier indexing. The historical inventories include redundant witnesses. Only the evidence bit plane changes from v19. The known and positive planes and both historical manifests agree byte for byte.

## Two uniform surfaces

Write $s_r=r-1/3$. Normalize a cut by $X=x/s_r$ and $Z=L/s_r$. [BeamSheet](lean/Odd/BeamSheet.lean) enforces three bounds wherever the price $P$ is nonzero,

$$
8|P|\le \min(U-X-Z,\ W-X-Z/2,\ W-X/2-Z).
$$

Both orientations use the same pricing function. The diagonal price vanishes and reflection negates it. Instead of fixing the exterior losses in advance, the verifier uses the actual maxima of the vertex expressions. For $t=8$ it suffices to check $(12-U)s_a\ge16$ at the initial rank $a$. For $t=9$ the two losses satisfy $(14-U)s_a\ge64/3$ and $(27/2-W)s_a\ge17$. Nonnegative slopes in $s_r$ extend these inequalities to the whole half-line. The second loss is essential at the corner of the enlarged set of cuts.

[BeamMove](lean/Odd/BeamMove.lean) proves propagation of the three affine feasibility inequalities along a window. The movement in unscaled coordinates is $(w-q,q-p)$. For low-cost windows the flat exterior is excluded by a separate argument in [BeamEight](lean/Odd/BeamEight.lean) or [BeamNine](lean/Odd/BeamNine.lean). Higher-cost windows can cross it. The resulting price is $2(r+1)r s_r P$. [BeamCertified](lean/Odd/BeamCertified.lean) instantiates the graph theorems with all the checks discharged.

| $t$ | $a$ | Active triangles | $U$ | $W$ |
|---|---|---|---|---|
| 8 | 89 | 3,320 | 11.81952118583 | 11.81932330827 |
| 9 | 550 | 7,905 | 13.95585756696 | 13.46589726484 |

The search allowed cuts along a transition direction when cuts along gate boundaries stalled. For a relevant triple it placed a line with normal $(p-q,w-q)$ at the median of the three vertex projections, so a change in slope can follow the direction of transport. Floating-point dual weights were heuristics. The frozen integer data and the exact gate, tail and boundary checks are sufficient to reproduce the proofs. One unused vertex in the small proposal has no effect on a face or an incidence test.

For $t=9$, [BeamJoin](lean/Odd/BeamJoin.lean) allows exact composition of 11 spatial groups. Each group cancels its internal directed edges against every antisymmetric edge function. The common test closes the 1,195 exposed edges with the exterior patch. The kernel checks all 7,905 active faces, the padding, the seams and the outer boundary. For $t=8$ the boundary uses the earlier direct audit. The [encoder](lean/tools/odd/beam/encode.py) regenerates all data modules and compares them with the committed files.

## C11 and the kernel

[BeamFlex](lean/Odd/BeamFlex.lean) replaces a worst-case correction in the endpoint reserve by a pointwise test. Whenever $c+e+f=R$ and $1\le u\le U$, it requires

$$
H_i(c,e)+A_i(c,e,u)+Kt\le H_{i+1}(e,f)+KU.
$$

It also checks $A_i=0$ on $c+e=R$, including both corners. Interior comparisons, coordinate tests, slopes and the extension beyond the cap remain part of the proof. [The input generator](lean/tools/odd/beam/compact.py) crops the original 39 layers to 25 for $t=8$ and 29 for $t=9$. No monotonicity of the correction array is needed. The 18 files, regenerated under `.lake/beam`, total 170,738,946 bytes including headers. Their Lean modules use 922,993,216 bytes of compiled objects in this run. The computations use `decide +kernel`. A malformed data loader could lose a witness but cannot prove a false comparison. [BeamLow](lean/Odd/BeamLow.lean) uses the checked tables in the graph proof.

## What fails at lower ranks

The next two obstructions address different proof methods. Neither is a counterexample to the graph classification.

1. [BeamBarrier](lean/Odd/BeamBarrier.lean) and [BeamLimit](lean/Odd/BeamLimit.lean) disprove **every** surface satisfying `Nine` and `Surface` with initial rank from 193 through 287. A path of 24 rational segments starts at $(13.4243764621,0.0326444212)$ and ends on the diagonal. Its start is beyond the side budget even at 287. Both endpoint prices must be zero. The verifier checks the affine gates at both ends of each segment, propagates them by convexity and handles the flat exterior explicitly. The integrated upper bound on 287 times the price change is $-197852583/10^{10}$. This contradicts zero. The rank comparison transfers the certificate to the entire stated range. Choosing more triangles cannot evade this calculation. The argument does not decide the feasibility of a new surface for 288–549.
2. [BeamDiscrete](lean/Odd/BeamDiscrete.lean) and [BeamSeparation](lean/Odd/BeamSeparation.lean) use actual full jumps in the strip verifier. With $A(x,L)=(F(x,L)-F(L,x))/2$, the size bound forces $A(2589,1)=0$ at rank 193. At 197 a chain of 158 windows of total cost $-76$ ending at $(560,560)$ forces $A(2589,1)>0$. Consequently `Block 193 b G` requires $b\le196$. For $(7228,6)$ the zero extension forces zero throughout 193–537. Another 441 jumps at 549 have cost $-1310$ and force a positive value. A polynomial representing this difference at fixed unscaled coordinates, even multiplied by a rank-dependent factor nonzero at 549, must have degree at least 345. This allows piecewise formulas, moving support and other normalizations. [The search](lean/tools/odd/beam/findpath.cpp) is incomplete. Only the displayed paths are used and checked.

## Compressed grids and remaining cost

[BeamPack](lean/Odd/BeamPack.lean) proves that a feasible block exists exactly when the reflected half-grid tests have a solution. Reflection swaps the endpoint excesses and reverses the window. Averaging the two inequalities preserves the price difference bound. Only one axis of slopes, one side of the diagonal for size and diagonal slopes, and one order of the outer widths in the frontier tests are needed.

For a v18 grid with integer prices $V$ and lower rank $a$, form $D(x,z)=V(x,z)-V(z,x)$. The half-grid price is $D/(2a)$. Store horizontal differences of $D$ starting at zero on the diagonal, biased by $2\lfloor43a/100\rfloor$. The slope bounds give a range of $0$ through $2(\lfloor85a/100\rfloor+\lfloor43a/100\rfloor)$. The diagonal and the outer zero region consume no fields. The [stream generator](lean/tools/odd/beam/pack.py) reproduces the original grid, verifies it over the integers and checks every decoded difference. It processes one block at a time. The [83 digests](lean/tools/odd/beam/tapes.csv) cover 513,517,257 fields of 9–11 bits, totaling **676,217,206 bytes** in place of 4,216,778,744 dense bytes. No dense grids are committed.

`Tape.recover` proves the difference summation identity and `Tape.claim` transfers the reduced conditions to the graph. The kernel has checked the theory and two short decoding examples. **The 83 complete sets of inequalities on these tapes remain external.** Their original verifier makes 14,249,714,839 explicit frontier comparisons. The 216 C11 cases still represent 31,710,212,264 listed checks and 44,215,532,976 original payload bytes. The current wide C11 implementation also requires $d\le960$. The next steps are a batched verifier of the reflected strips with proved affine endpoints and an alternative to materializing square arrays for every C11 cap. Merely shrinking the serialized payload leaves the evaluation cost and compiled terms.

## Reproduction and audit

Use the pinned Lean 4.37.1 and Mathlib environment, Python 3.10+ and a C++17 compiler. From `lean/`, fetch the Mathlib cache with `lake exe cache get` on a fresh checkout. The default targets predate these large proof modules. Use the named build below, which also prepares the inherited inputs. The build script serializes the heavy checks for lower memory use.

~~~sh
bash tools/odd/build-v20.sh
bash tools/odd/audit-v20.sh
bash tools/odd/replay-v20.sh
python3 tools/odd/beam/query.py --check
python3 tools/odd/beam/query.py 88 8
python3 tools/odd/beam/query.py 89 --d 2128
python3 tools/odd/beam/query.py 549 9
python3 tools/odd/beam/query.py 550 --d 14841
node tools/odd/beam/check_ui.mjs
~~~

Node 18+ is optional for testing the offline page. These additional commands reproduce the jump searches, regenerate the 83 tapes against their digests, or rerun the remaining individual external checks. The two C11 commands are expensive.

~~~sh
python3 tools/odd/beam/paths.py
python3 tools/odd/beam/pack.py --all
python3 tools/odd/weave/reproduce.py --block 8 33 88
python3 tools/odd/weave/reproduce.py --block 9 33 192
~~~

The optional [pricing script](lean/tools/odd/beam/reprice.py) uses NumPy, SciPy and HiGHS. It recomputes the heights on the frozen planar triangulations, restoring the original LP vertex order from the two `.order` files. It writes into a fresh directory. Both results were [byte-identical here](out/odd-v20/pricing.txt). The initial mesh search is not required for checking a witness.

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 tools/odd/beam/reprice.py /tmp/new-612-v20
~~~

[The build](out/odd-v20/build.txt) completed 21,603 jobs with historical dependencies cached. [The audit](out/odd-v20/audit.txt) checks 80 transitive reports against `propext`, `Classical.choice` and `Quot.sound` and 58 examples. [Leanchecker](out/odd-v20/replay.txt) replayed all 53 new library modules in groups. [The controls](out/odd-v20/controls.txt) include an exhaustive JavaScript comparison to the CSV, the two full-jump searches and the evidence-plane comparison. [All 83 grids](out/odd-v20/packing.txt) were regenerated and packed in this run. The 216 external C11 results are inherited. A clean rebuild of historical dependencies and the direct evaluation of `residualTest` were not performed.

Related work includes [Kitamura](https://github.com/KitaKen1/erdos-612-lean) for $r=2$, [Chen–Chen](https://arxiv.org/abs/2609.03346) for sufficiently large degrees and [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite searches. No priority claim is made for those results.
