# Erdős 612(ii) · v19

Parent [v18](PART-II-V18.md), commit `d528dc77966ab10a3ad8eda468573a0b092cad1b`. This work concerns part (ii) only. No independent review of v19 has taken place.

**The kernel now covers all but 1,667 admissible pairs.** The explicit answer is unchanged from v18. Those 1,667 positive answers still use external integer verification. The full classification has no unevaluated entries, but an unconditional Lean proof of the entire table remains open.

## Statement and classification

For integers $r\ge2$ and $t\ge1$ put $d=t(3r-1)$. Write $B(r,t)$ for the existence of a constant $C$ such that every finite connected simple $K_{2r+1}$-free graph of minimum degree **exactly** $d$ satisfies
$$
\operatorname{diam}(G)\le \frac{3r-1}{r}\frac{|V(G)|}{d}+C .
$$
The constant can depend on the pair and precedes the quantification over graphs. Compare [the problem, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf), [the explicit theorem](lean/OddAtlas.lean) and [the equivalent eventual formulation](lean/Odd/Eventual.lean). The latter allows an order cutoff depending on the pair. For smaller orders the bound on the diameter by the order absorbs the cutoff into $C$.

Combining the two levels of evidence gives the following rule. The negative direction is proved for **every** admissible pair in Lean by `Progress.necessary_rule`. The disjoint rows are checked against `Progress.rule` in [OddAtlasTests](lean/OddAtlasTests.lean).

| $r$ | All positive $t$ satisfying the bound |
|---|---|
| 2 | Every $t$ |
| 3 | $t\le21$ |
| 4 | $t\le16$ |
| 5, 6 | $t\le14$ |
| 7 | $t\le13$ |
| 8, 9, 12 | $t\le11$ |
| 10, 11, 13, 14, 15 | $t\le9$ or $t=11$ |
| At least 16 | $t\le9$ |

In `E612.Odd.Atlas` the following theorems specify the exact status.

* `original` and `asymptotic` give the biconditional outside `remaining`. `kernel_answer` connects the reference reader to the graph definition.
* `through_seven` proves the bound for all $1\le t\le7$. `other_columns` gives the full rule whenever $t$ differs from both 8 and 9.
* `complete_tail` and `tail_eventual` give the unconditional biconditional $B(r,t)\leftrightarrow t\le9$ for all $r\ge1600$.
* `finite_reduction` proves that the global eventual biconditional is equivalent to the two positive graph assertions for $t=8,\ 24\le r\le114$ and $t=9,\ 24\le r\le1599$. It makes no assumption on the form of a proof.
* `conditional` and `conditional_eventual` prove the global biconditional given [`Pending`](lean/Odd/AtlasQuery.lean). Its fields are still outstanding. They ask for 260 individual `Catalog.Valid` witnesses and one `Strip.Block` witness for each of the 175 published intervals. These conditions suffice. A proof via other potentials could bypass both fields.

## Inventory

The [reader](out/odd-v19/consulta.html) covers the entire domain. The [bit planes](out/odd-v19/catalog.json) retain the original v10 universe, in which every answer is positive. Each plane has 863,360 bytes, with five high padding bits zero. Read `known.bits` before `positive.bits`. A set bit in `kernel.bits` denotes an unconditional proof. Outside this universe the previous classification applies.

| $t$ | v10 ranks | Kernel | Individual C11 only | Lattice only | Unknown |
|---|---|---:|---:|---:|---:|
| 6 | 19–80 | 62 | 0 | 0 | 0 |
| 7 | 19–278 | 260 | 0 | 0 | 0 |
| 8 | 19–462871 | 462762 | 91 | 0 | 0 |
| 9 | 19–6443718 | 6442124 | 169 | 1407 | 0 |
| Total | | 6905208 | 260 | 1407 | 0 |

`individual_count`, `block_count`, `total_count` and `kernel_count` prove the cardinalities in Lean. The [serialization checks](out/odd-v19/controls.txt) compare v18 and v19 byte for byte on both answer planes and the two external manifests. The new kernel bits are exactly the following disjoint ranges. The underlying surface proofs are valid throughout the infinite tails starting at their lower bounds.

| $t$ | Newly assigned ranks | Pairs | Checked data |
|---|---|---:|---|
| 8 | 193–11432 | 11240 | 1189 faces from v17 |
| 9 | 3000–99980 | 96981 | 1903 faces from v17 |
| 9 | 1600–2999 | 1400 | 2608 faces from v18 |
| 6 | 32–80 | 49 | 157 new faces |
| 7 | 34–278 | 245 | 1383 new faces |
| 8 | 115–192 | 78 | 1002 new faces |
| 7 | 24–33 | 10 | Ten complete C11 checks |

This transfers **110,003** pairs into the kernel. Of the 642 individual obligations in v18, 372 are now proved uniformly by three new surfaces, 10 use their actual C11 data and 260 still rely on external checks. The [interval CSV](out/odd-v19/intervals.csv) records the source used on each overlap.

## Checking all 8,242 faces

All six certificates use exact rational geometry and integer tests. The three historical certificates have 5,700 faces altogether. The [new proofs](lean/Odd/AtlasSurfaces.lean) use exactly the encoded v18 vertices and faces. The [new smaller-rank certificates](lean/Odd/AtlasShort.lean) use another 2,542 faces. In addition the kernel checks the flat exterior triangles on all six surfaces.

1. For a face with slopes $a,b$ the test at base rank $r_0$ is
   $$
   r_0\big(p+q+w-3t-a(w-q)-b(q-p)\big)\ge [q-t]_+.
   $$
   The three feasibility inequalities are affine in the location on the face. [AtlasCode](lean/Odd/AtlasCode.lean) splits the box of positive $p,w$ at fixed $q$. A successful lower corner covers the whole rectangle by monotonicity, proved from the signs and the lower bound on the coefficient of $q$. A rejection needs a strict bound at all three vertices. A singleton may also be excluded by the exact equality restriction or a nonnegative linear combination of the three gate residuals, strictly negative at all vertices. Barycentric interpolation proves that a feasible point cannot be discarded, including on an edge or at a vertex. [AtlasProof](lean/Odd/AtlasProof.lean) and [AtlasGates](lean/Odd/AtlasGates.lean) verify this logic. The remaining tails are checked explicitly by monotonicity. For $t=6$ the range starts at $q=5$ and two extra extreme tests are included. The search tree is a hint. Every branch used to prove an inequality is checked.
2. On $0\le z\le x$ a flat fan extends each surface to $x+z=80$. [AtlasEdges](lean/Odd/AtlasEdges.lean) proves that the sorting routine preserves multiplicities. Equality of the sorted directed edge lists gives [cancellation](lean/Odd/AtlasChain.lean) for every antisymmetric edge function. The labels include heights. The outer sides lie on $z=0$, $x=z$ and the roof from $(80,0)$ to $(40,40)$.
3. [AtlasWinding](lean/Odd/AtlasWinding.lean) and [AtlasCover](lean/Odd/AtlasCover.lean) count faces containing a regular interior point by an oriented ray. The boundary contribution is one. For two nearby regular points use a common ray coordinate constant on their joining line. Only edges on lines through the original point can change contribution. Weighting each change by the affine height on its edge line and cancelling proves agreement of the limiting values. [AtlasNear](lean/Odd/AtlasNear.lean) constructs the rational probes and proves coverage and agreement on closed faces. There is no generic-position premise on a queried point.
4. The diagonal price is zero, so exchanging coordinates and negating the price agrees there. [AtlasSplit](lean/Odd/AtlasSplit.lean) subdivides any rational segment along the finitely many supporting lines and their reflections, the diagonal and the roof. [AtlasTrace](lean/Odd/AtlasTrace.lean) and [AtlasWalk](lean/Odd/AtlasWalk.lean) prove the affine increment with its guard at the closed left endpoint. This produces the actual surface witnesses required by the previous graph reductions.

## Shorter endpoint reserve

For $t\in\{6,7,8\}$ and $r\ge32$, [AtlasEnd](lean/Odd/AtlasEnd.lean) proves the endpoint payment with reserve 16. In the notation of [v17](PART-II-V17.md), put $D=y-d/2$, $\ell=D-w$, $g_x=r-x/p$, $g_y=r-y/q$, $g_z=r-z/w$. At a single outgoing cut the payment $B$ satisfies
$$
 B\ge p g_x^2/2+3qg_y^2/2+2\ell g_y,\qquad
 B\ge r(r+1)[\ell-16]_+/4.
$$
For $D\ge16$ and $q\le D$ use $x\le12r$, $D\le p$ and $\ell\le(r+1)q$, completing squares at $g_x=7r/20$ and $3qg_y=-2\ell$. For $q>D$ use $y\le12r+q$ and the square at $g_y=r/3$. For $D<16$ the price allowance vanishes. The delicate case $2q=3t,\ g_y<0$ uses
$$
 p(g_x+g_y)+w(g_y+g_z)=(p+w-q)(r+g_y)-(q-t).
$$
Nonnegativity forces the integer inequality $p+w\ge q+1$, raising the left side to at least 26.

[AtlasRange](lean/Odd/AtlasRange.lean) shows that a transfer with $p+q+w\le3t$ has both endpoint sums below $k(r-1/3)$ for $k=8,10,11$ respectively. Hence a flat exterior beyond these cutoffs is safe. The corresponding bounds on $x+z+8|P(x,z)|$ for nonzero price are $8.40,10.02,11.85$. Multiplication by $r-1/3$ gives at most $d/2-16$ from ranks $32,34,115$. [AtlasLocal](lean/Odd/AtlasLocal.lean) proves the cyclic cancellation and uses the exact word reduction back to graphs.

The remaining $t=7$ gap is [closed directly](lean/Odd/AtlasSeven.lean). The first attempt exposed the previous test's $d\le640$ restriction at $d=686$. [AtlasWide](lean/Odd/AtlasWide.lean) re-proves the packed-coordinate bounds for $d\le960$, $U\le60$, $R=d+U\le1020$ and $N\le1042441$. In particular $2R\le2040$ fits the 11-bit mask. This preserves the old proof and checks the same C11 rows. Ten witnesses are regenerated into `.lake/atlas`. Their hashes ensure reproducibility. The Lean data modules check every wall and transfer using `decide +kernel`.

## Why the lattice data remain necessary for this proof

[AtlasJump](lean/Odd/AtlasJump.lean) rules out a direct extension by rescaling or monotonically rounding the fixed 1600 surface. At $r=193$, $d=5202$ the cyclic widths
$$
 (371,1187,3654,375,1176,5202,727,1288,3194,736,1276,5202)
$$
pass the exact pivot inequalities and all local colour tests, including wraparound. Write $F(x,z)=P(x/(r-1/3),z/(r-1/3))$ using that surface. The two selected jumps give
$$
 F(1176,375)>F(1187,371),\qquad F(1276,736)<F(1288,727).
$$
The triples $(10,14,3)$ and $(7,16,4)$ both sum to 27 and require strictly negative price increments. The first jump excludes every nondecreasing relabelling of $F$, the second excludes every nonincreasing one. The order comparisons use the actual triangles at indices 374, 364 and 25. This word has mass $24388>20844$. It is a counterexample to the reuse strategy only. It gives no counterexample to the graph bound. A change of shape, dependence on another state or a proof restricted to deficient cycles remains possible.

The unresolved C11 rows have 34,574,598,461 listed checks and 48,176,489,712 bytes of dense input before packing. Many also exceed the new coordinate range. The 175 lattice blocks use 10,719,366,161 prices and 145,522,630,103 comparisons after pruning. At four bytes per price that is another 42,877,464,644 bytes. In the first block, 2,744,411 second differences along diagonals are nonzero among 3,680,728 prices. Simple affine runs on these rows would be expensive. These are measurements of the existing representations. They do not give a lower bound for all possible proofs. A useful next target is a checker for strips in [grid.cpp](lean/tools/odd/strip/grid.cpp) using packed comparisons, with a proof of the endpoint guards and a way to share or synthesize the row data within the kernel.

## Reproduction

Use the pinned Lean and Mathlib versions, Python 3.10+ and a C++17 compiler. From `lean/`, on a fresh checkout fetch the Mathlib cache with `lake exe cache get`. The following commands include all new data modules. The first script prepares the inherited Weave inputs and the ten new C11 inputs before `lake build OddAtlas`. The second regenerates the data and runs the axiom audit. The third replays the new modules by group.

~~~sh
bash tools/odd/build-v19.sh
bash tools/odd/audit-v19.sh
bash tools/odd/replay-v19.sh
python3 tools/odd/atlas/query.py --check
python3 tools/odd/atlas/query.py 33 7
python3 tools/odd/atlas/query.py 114 8
python3 tools/odd/atlas/query.py 115 --d 2752
python3 tools/odd/atlas/query.py 1599 9
python3 tools/odd/atlas/query.py 1600 9
node tools/odd/atlas/check_ui.mjs
~~~

Node 18+ is optional for testing the HTML. The generated surface data modules can be regenerated with `--write` on `generate.py`, `edges.py` and `short.py` under `tools/odd/atlas`. The build uses the frozen witnesses. The [optional numerical search](out/odd-v19/search.txt), using NumPy, SciPy and HiGHS, reproduced all three new files byte for byte here. It writes to a new directory. Other solvers may produce different meshes. No optimization result is needed to verify the witnesses.

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 tools/odd/atlas/search.py /tmp/new-612-short
set -o pipefail
g++ -std=c++17 -O3 tools/odd/strip/grid.cpp -o /tmp/v19grid
/tmp/v19grid 193 195 --emit | python3 tools/odd/atlas/footprint.py --sample
~~~

To independently regenerate just the outstanding external data use the following expensive commands. See [v18](PART-II-V18.md) for the lattice algorithm and [v15](PART-II-V15.md) for the earlier C11 runs.

~~~sh
python3 tools/odd/weave/reproduce.py --block 8 24 114
python3 tools/odd/weave/reproduce.py --block 9 24 192
python3 tools/odd/strip/blocks.py --all --jobs 2
~~~

The [incremental build](out/odd-v19/build.txt) completed 21,496 Lake jobs with dependencies cached. The [audit](out/odd-v19/audit.txt) checks 96 transitive reports against `propext`, `Classical.choice` and `Quot.sound` and 58 examples, including malformed inputs, exact degrees and the nonmonotone exceptions. [Leanchecker](out/odd-v19/replay.txt) replayed all 47 new library modules. [Controls](out/odd-v19/controls.txt) include an exhaustive JavaScript comparison with the CSV. This run regenerated the first lattice block, checked interval guards on all 175 blocks and compared both historical manifests. It did not repeat the other 174 full lattice calculations, the 260 remaining C11 searches or a clean build of historical dependencies.

For related work see [Kitamura](https://github.com/KitaKen1/erdos-612-lean) for $r=2$, [Chen–Chen](https://arxiv.org/abs/2609.03346) for sufficiently large degrees and [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite searches. This checkpoint makes no claim of priority for those results.
