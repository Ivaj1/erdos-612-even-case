# Erdős #612(ii) with fixed minimum degree

For the improved bounds and current inventory see [v5](PART-II-V5.md). This historical report extends the [second report](PART-II-V2.md) and supersedes its inventory. The previous theorem files, including part (i), are unchanged. Astra Max generated the results. Max reports a successful Lean build and kernel replay for all 127 new library modules. See the [verification record](REVIEW-V3.md) for the checks performed by Astra Medium. Human review and priority remain unconfirmed.

## Scope and results

**All remaining evaluations now lie in a finite set.** For every $r\ge553\,313\,207\,425\,537$ the answer to (ii) is positive exactly when $1\le t\le9$. The explicit classification for all ranks is still incomplete. The remaining set is far too large to enumerate by the earlier algorithm.

Fix integers $r\ge 2$ and $t\ge 1$ and put $d=t(3r-1)$. The [original problem of Erdős, Pach, Pollack and Tuza, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf) asks for a constant depending on the fixed parameters such that every finite connected $K_{2r+1}$-free graph of order $n$, diameter $D$ and **minimum degree exactly $d$** satisfies

$$ D \le \frac{3r-1}{rd}n + O_{r,d}(1) = \frac{n}{rt} + O_{r,d}(1). $$

Lean proves the stronger bound $rt(D+1)\le n$ throughout the following new ranges.

| Multiplier | Ranks covered here | Lean result in `E612.Odd` |
|---|---|---|
| 6 | $r\ge380$ | `sixth` |
| 7 | $r\ge3262$ | `seventh` |
| 8 | $r\ge22\,746\,249\,319\,417$ | `eighth` |
| 9 | $r\ge553\,313\,207\,425\,537$ | `ninth` |
| 4 through 9 | $13\le r\le15$ | `through_fifteen` together with the previous first three multipliers |

The numerical cutoffs are sufficient for the certificates. They have no asserted optimality. No monotonicity of the truth value in either parameter is used.

| Rank | Explicitly true multipliers | Explicitly false multipliers | Remaining evaluations |
|---|---|---|---|
| 2 | all | none | none |
| 3 | 1–21 | ≥22 | none |
| 4 | 1–16 | ≥17 | none |
| 5–6 | 1–14 | ≥15 | none |
| 7 | 1–13 | ≥14 | none |
| 8–9 | 1–11 | ≥12 | none |
| 10–11 | 1–9 and 11 | 10 and ≥12 | none |
| 12 | 1–11 | ≥12 | none |
| 13–15 | 1–9 | ≥10 outside the inventory | listed values ≥10 |
| 16–63 | 1–3 | ≥10 outside the inventory | 4–9 and listed values ≥10 |
| 64–379 | 1–4 | ≥10 outside the inventory | 5–9 and listed values ≥10 |
| 380–383 | 1–4 and 6 | ≥10 outside the inventory | 5, 7–9 and listed values ≥10 |
| 384–506 | 1–4 and 6 | 12 and ≥14 | 5, 7–11 and 13 |
| 507–1023 | 1–6 | 12 and ≥14 | 7–11 and 13 |
| 1024–3261 | 1–6 | ≥10 | 7–9 |
| 3262–22,746,249,319,416 | 1–7 | ≥10 | 8 and 9 |
| 22,746,249,319,417–553,313,207,425,536 | 1–8 | ≥10 | 9 |
| ≥553,313,207,425,537 | 1–9 | ≥10 | none |

The exact interval inventory contains **576,059,456,794,168 pairs** needing further explicit evaluation.

| Multiplier | Inclusive interval of pending ranks | Number |
|---|---|---:|
| 4 | 16–63 | 48 |
| 5 | 16–506 | 491 |
| 6 | 16–379 | 364 |
| 7 | 16–3,261 | 3,246 |
| 8 | 16–22,746,249,319,416 | 22,746,249,319,401 |
| 9 | 16–553,313,207,425,536 | 553,313,207,425,521 |
| 10–418 | [unchanged previous list](lean/tools/odd/coverage.csv) | 45,097 |

The counts are arithmetic on interval lengths, with separate Python checks. Lean proves the range descriptions and global finiteness. The small number quoted in the previous report excluded the four entire columns 6–9, which were unbounded at that time. All counts here refer only to this explicit evaluation scheme.

* [OddInfinite.lean](lean/OddInfinite.lean) gives the public results. In `E612.Odd.Ranges`, `extra_true` covers the new inputs and `explicit_sharp` states the stronger bound directly for graphs. It uses the previously established equivalence with the sharp bound. `large_iff`, `large_degree` and `large_asymptotic` classify the largest ranks in terms of the multiplier, degree and original graph statement. `pending_bounds` and `finite_pending` bound all remaining evaluations.
* `verdict r t` returns `some true`, `some false` or `none`. The latter means that this explicit list has no verdict. Its meaning is specified by `verdict_some`, `verdict_none`, `mem_pending`, `low_pending`, `high_pending`, `medium_pending` and `large_pending`.
* `resolve` is a total Boolean criterion. The previous exact finite procedure handles the remaining inputs and can be very expensive. See `uses_search`, `same`, `resolve_iff`, `resolve_original`, `resolve_eventual` and `resolve_sharp`. Both the all-orders and sufficiently-large-orders interpretations of the bound are covered. See [Eventual.lean](lean/Odd/Eventual.lean).
* [pending.csv](lean/tools/odd/pending.csv) lists inclusive intervals of ranks with the same pending multipliers. The last row extends indefinitely and contains zero pending values. [coverage.csv](lean/tools/odd/coverage.csv) still applies without changes for $t\ge10$. The [offline calculator in Spanish](lean/tools/odd/explorar-v3.html) uses integer arithmetic to display explicit answers. It does not check proofs.

## Direct triangular certificates for 6 and 7

The proof extends the triangular potentials of the [second report](PART-II-V2.md). Let $c,e,f$ be three consecutive positive layer sizes, let $u$ be the excess over $d$ of the preceding triple ending in $e$, and let $w=c+e+f-d$. The layer argument gives $u,w\ge1$, $e\le2rw$ and $cw+eu\le2ruw$. Here $u$ is attached to $c$ and $w$ to $e$. A bounded potential $Q$ is sufficient if every step satisfies

$$ Q(c,e,u)+3Nbt \le Q(e,f,w)+3Nbw. $$

The parameters are grid size $N$, excess cap $U$, denominator $b$, slope floor $L$, shift $h$, and starting rank $R$.

| $t$ | $N$ | $U$ | $b$ | $L$ | $h$ | $R$ | Triangles |
|---|---|---|---|---|---|---|---|
| 6 | 172 | 28 | 2048 | 1118 | 61 | 380 | 29,584 |
| 7 | 193 | 36 | 2048 | 1228 | 82 | 3262 | 37,249 |

Set $M=9tr+3h$ and $X(a)=N(3a+h)$. Writing $x=X(c), y=X(e), z=MN-x-y$, one has

$$ X(f)-z=3N(w-t). $$

The interpolated height is cyclically invariant under $(x,y,z)\mapsto(y,z,x)$. The potential is that height plus $3N$ times a correction indexed by the triangle and $\min(u,U)$. All corrections lie in $[0,(U-t)L]$. If $w\ge U$, the slope floor pays the entire possible drop in the correction. Otherwise the displacement has absolute value at most $M$, so only the starting triangle and at most two neighboring triangles are needed. The shift keeps all required coordinates positive, with $Nh\equiv1\pmod 3$ preventing ambiguous boundaries.

The rank can be removed from every required feasibility test. For a quantity $a$ and constants $b',z'$ the inequality

$$ (9tr+3h)a\le6Nrb'+Nhz' $$

implies either $3ta\le2Nb'$ or $(9tR+3h)a\le6NRb'+Nhz'$. In the second case the difference of the two sides increases with $r$, so the implication follows from $r\ge R$. See `Mesh.test_affine` and `Mesh.feasible_of`. This is a one-way enlargement of the tested region. A failed search in that region cannot establish a counterexample.

[MeshStep](lean/Odd/MeshStep.lean), [MeshMotion](lean/Odd/MeshMotion.lean) and [MeshBound](lean/Odd/MeshBound.lean) establish the motion inequality, telescope it over BFS layers and bound both endpoints. [MeshTransfer](lean/Odd/MeshTransfer.lean) specifies the discrete inequalities. The proof of the graph bound uses the earlier layer lemmas for the original graph assumptions.

### Verification and discovery

The inputs are integer vertices in [packed6.txt](lean/tools/odd/packed6.txt) and [packed7.txt](lean/tools/odd/packed7.txt). Each starts with $t,N,U,R,b,L$ in that order, followed by the $N^2$ cyclic grid values. [mesh_relax.cpp](lean/tools/odd/mesh_relax.cpp) computes proposed correction labels by integer relaxation. [mesh_data.py](lean/tools/odd/mesh_data.py) emits the data and proofs. No assumption about convergence, solver correctness, or the choice of cutoffs enters the packed proof.

[MeshFast](lean/Odd/MeshFast.lean) checks whole squares of excess pairs using 24-bit lanes of natural numbers. The proof in [MeshPack](lean/Odd/MeshPack.lean), [MeshMasks](lean/Odd/MeshMasks.lean), [MeshCompare](lean/Odd/MeshCompare.lean) and [MeshParallel](lean/Odd/MeshParallel.lean) shows that the masks include every required pair and that the comparisons imply every required inequality. The auxiliary scalar checker in [MeshCheck](lean/Odd/MeshCheck.lean) has a separate soundness proof. [MeshWindow](lean/Odd/MeshWindow.lean) proves that a sliding window of five consecutive target words gives the identical result for each row. The first two blocks for 7 use the direct packed checks. All other blocks reuse those words. Every data row is proved by kernel reduction. Ranks 13 through 15 use the existing `Table.Thirty` theorem and 18 new finite tables.

The optional [search program](lean/tools/odd/search_mesh.py) uses a sparse linear program and a regularized primal-dual iteration to find candidate vertices. It keeps only correction indices selected by some incoming cutoff, plus endpoints. Rounding and recomputation can fail. The integer and Lean checks are independent of these search choices. For 6 and 7 the candidate search began at ranks 384 and 4096 respectively and a new relaxation lowered each sufficient rank. Numerical exploration of the remaining cases has no role in the theorems.

## Averaging translations for 8

For $t=8$ a local calculation followed by finite averaging gives a different proof. The data in [still8.txt](lean/tools/odd/still8.txt) use $N=301$, $U=42$, $b=2048$ and $L=1116$. There are $90\,601$ triangles. The local checker [StillCheck](lean/Odd/StillCheck.lean) requires one extra unit of credit whenever $w\ne t$. It compares the corrections in the same triangle after rotation, without testing all neighboring triangles. [StillSound](lean/Odd/StillSound.lean) proves that each packed check implies the required integer inequalities. [StillSlots](lean/Odd/StillSlots.lean) proves equality with the implementation that consumes the labels of each word successively. The first block uses the direct implementation and the rest use that equality.

The argument that justifies this simplification is essential. For these parameters put

$$
B=(U-t)L+t\cdot69631+1=594993,\quad k=2B,\quad s=3NU,
\qquad h=1+9U(k+1),\quad R=4NhU+1.
$$

Here $69631$ bounds the sum of the denominator and a difference of two unsigned 16-bit heights. This conservative bound and the separation needed between translates explain the very large $R$.

* For each $0\le i<k$, shift the three coordinates by $si$ times each of the three cyclic permutations of $(1,1,-2)$. The shifts sum to zero. The potential is the sum over all these translations. Under a layer step the orientations permute, so the sum still telescopes. See [StillAverage](lean/Odd/StillAverage.lean).
* The check of `Still.Safe` guarantees the shifted coordinates remain positive and unambiguous in the region used for $w<U$. For each of the two rank tests, the translated inequality has the form $Ma\le 6Nrb'+4NhU$. If $3ta>2Nb'$, integrality gives $3ta\ge2Nb'+1$, contradicting $3r>4NhU$. Thus even the first branch of the earlier feasibility test suffices. See [StillShift](lean/Odd/StillShift.lean).
* The displacement $3N(w-t)$ has absolute value at most $s$ for $w<U$. At fixed orientation, the two types of grid boundary are detected by the quotients of $z$ and of $y+z$ by $M$. As $i$ varies, each coordinate in these tests moves by signed steps of size $s$ or $2s$ and the whole range including the displacement is shorter than $M$. Hence each type of boundary is crossed by at most one translate. [StillCross](lean/Odd/StillCross.lean) proves this counting statement including either sign and equality at boundaries.
* For $w\ne t$ and $w<U$, charge one unit for each translate and subtract $B$ for each of the two possible boundary crossings. Away from boundaries the extra unit follows from the local check. At a crossing the budget on the corrections and the absolute slope bound suffice. The sum of the credits for each orientation is at least $k-2B=0$. For $w=t$ the displacement vanishes. For $w\ge U$ the lower slope bound handles the whole step. See [StillStep](lean/Odd/StillStep.lean). [StillBound](lean/Odd/StillBound.lean) sums the resulting inequality over the graph layers.

These arguments use symbolic finite sums. The kernel does not need to enumerate the translations or the ranks. The choice of $R$ supplies a sufficient condition for the proof, with no associated claim of failure at $R-1$.

## Adaptive triangles for 9

Large uniform searches failed to provide a usable stationary certificate at $t=9$. A numerical search with variable resolution succeeded. [adaptive9.txt](lean/tools/odd/adaptive9.txt) specifies a subdivision with signed heights. The proof uses a fine grid with

$$
N=2848,\qquad U=36,\qquad b=65536,\qquad L=33423.
$$

The bounds on the correction and on the directional rises are $902421=(U-t)L$ and $33423\le S\le131071$. [WideShift](lean/Odd/WideShift.lean), [WideStep](lean/Odd/WideStep.lean), [WideAverage](lean/Odd/WideAverage.lean) and [WideBound](lean/Odd/WideBound.lean) give the averaging argument with 24-bit heights. The second, rank-dependent branch of the feasibility test is unnecessary. The same integrality argument as for 8 gives the first branch directly. The cost is $902421+9\cdot131071+1=2082061$, so $k=4164122$, $h=1349175853$ and $4NhU+1=553313207425537$. This is a sufficient rank.

### Data and local checks

The stored subdivision has 79,867 representatives up to permutation, at resolutions 178, 356, 712, 1424 and 2848. A tile at resolution $n$ has side $a=N/n$ in fine units, local indices $i,j,k$, and orientation $s\in\{0,1\}$ satisfying $i+j+k+1+s=n$. Its lower corner is $(ai,aj,ak)$. The vertices of the triangle are obtained by adding the three cyclic permutations of $a(1-s,s,s)$. The three last integers of each record are the respective signed heights. These determine the affine interpolation in that tile. The first line lists the initial resolution, the final resolution, the denominator and the number of records.

Use lower corners $I,J,K$ in fine units. For a transition from the first to the second coordinate, test every $1\le u\le36$ and $1\le w<36$ such that

$$
27J\le5696w,\qquad \bigl(u=36\quad\text{or}\quad
27(Iw+Ju+as\min(u,w))\le5696uw\bigr).
$$

Write $S_y$ for the denominator plus the vertical difference of the height in the rotated triangle. The required inequality is

$$
g_x(u)-g_y(w)+\mathbf 1_{w\ne9}\le(w-9)S_y.
$$

Test the other directions by rotation. [AdaptivePack](lean/Odd/AdaptivePack.lean) proves that a packed word of 35 labels yields both a matrix of constant rows and a matrix of constant columns, with a final zero slot at 36. [AdaptiveTest](lean/Odd/AdaptiveTest.lean) verifies the masks and every required inequality. The graph of feasible steps on one coarse triangle contains all the steps needed on any fine triangle inside it. In orientation 1 the two nonnegative coordinate increments plus the fine orientation sum to at least $a$. Multiplying by $\min(u,w)$ gives the required comparison. See `Rule.sub` in [AdaptiveTile](lean/Odd/AdaptiveTile.lean).

### Gluing and symmetry

* [AdaptiveSurface](lean/Odd/AdaptiveSurface.lean) defines heights by cyclic symmetry and complementation under transpositions, with centre 7,000,000. It checks constancy of the two independent differences on each tile by comparing packed rows. The third rise is determined by the sum of all three, $3b$. Ties on the boundary of the sorted sector are checked against the exact vertex formula.
* [AdaptiveTree](lean/Odd/AdaptiveTree.lean) covers the sorted sector by 5,370 roots. Each split creates the three corner triangles and one central triangle. The 85,013 leaves in the Lean check include extra refinements through ties. The proof uses integer inequalities to show every sorted unit triangle lies in a checked leaf. A malformed offset to a child in the bit stream would still have to supply a proof for that very child.
* Reflection reverses the order of the transitions. For an eligible argument $v<36$ at a coordinate with rise $S$, use the transformed correction $\max(0,902421-g(v)-(v-9)S+\mathbf 1_{v\ne9})$. Use zero at 36 and when the single-coordinate test fails. The transition from 36 to $v$ gives the upper bound. An ordinary transition with the two arguments reversed gives the new inequality. When the incoming correction is zero, the budget bound suffices. See `Rule.reverse` and `Possible.swap`.
* For a given fine triangle each of its rotations has a triple of valid corrections. [AdaptiveFees](lean/Odd/AdaptiveFees.lean) takes the pointwise maximum of the aligned triples so that independently chosen witnesses agree under rotation. A maximum preserves the inequalities, including on the central triangle. [AdaptiveGlobal](lean/Odd/AdaptiveGlobal.lean) extends the heights periodically, checks the seams and proves the slope bounds on the entire plane. [AdaptiveBridge](lean/Odd/AdaptiveBridge.lean) connects the result to the layer argument. [AdaptiveTable](lean/Odd/AdaptiveTable.lean) assembles the kernel computations.

[adaptive9.cpp](lean/tools/odd/adaptive9.cpp) supplies a separate integer check and regenerates the corrections. It expands the data into 478,381 oriented tiles, checks all 4,059,825 vertices and 8,111,104 unit triangles, and tests 442,732,282 local inequalities in both orientations. It uses a different shift of 8,388,608 for its vertex check. Differences are invariant under a common shift. Its measured rises range from 34,088 through 123,706 and the maximum correction is 865,867. The [Lean data generator](lean/tools/odd/adaptive_data.py) uses the smaller shift on the sorted sector. The C++ checks and all the numerical search choices are outside the trust base of the Lean proof.

### Search notes

A stationary search using 541 uniform divisions and more than 5.6 million constraints did not yield positive slack. A separate linear program on the vertex heights used necessary inequalities obtained by summing transitions around short cycles. Six-step walks were tested locally while clipping the polygon of possible slopes. Refining selected triangles with high dual weights gave a candidate that could be rounded. This approach was used for discovery only. No completeness or infeasibility result for that numerical optimization is needed. The stored subdivision and integer regeneration suffice to reproduce the proofs.

## Attribution and review status

The [first report](PART-II.md), [second report](PART-II-V2.md) and [proof notes](lean/ODD-PROOF.md) give the provenance of the earlier arguments and Lean sources, including the license for reused code. In particular, [Cambie and Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) discuss repeatable layers and finite searches. [Kenta Kitamura](https://github.com/KitaKen1/erdos-612-lean) proves the stronger $K_5$ result and gives a $K_7$ counterexample at $d=800$. [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) reports independent checks concerning Kitamura's result. [Hangdi Chen and Yaojun Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) give counterexamples for $r\ge4$ with $d\ge6(6r-5)(2r-1)(3r-1)$, restricted here to the prescribed multiples. The general conjecture was already false. The focus here is the classification at fixed parameters. These references provide no independent review of the new ranges.

## Reproduction

Use the pinned Lean and Mathlib versions in [lean-toolchain](lean/lean-toolchain) and [lake-manifest.json](lean/lake-manifest.json). The following commands start in the repository root. The first script builds the large certificates in separate invocations to control memory. It ends with the default build and the two axiom audits. The local verification used cached dependencies and ran independent blocks in small groups on a four-CPU, 16 GiB cloud machine. A cold build and replay can take several hours.

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 bash tools/odd/build-v3.sh
bash tools/odd/replay-v3.sh
bash tools/odd/audit-v3.sh --node
```

Max’s full default build completed with 18,899 jobs including cached dependencies. [OddInfiniteTests.lean](lean/OddInfiniteTests.lean) checks the boundary examples and reports the dependencies for 76 results. All reports use at most `propext`, `Classical.choice` and `Quot.sound`. The previous suite contributes another 49 reports. See [the audit](out/odd-v3/audit.txt) and [the regression check](out/odd-v3/regression.txt). The separate [inventory inspection](out/odd-v3/inspection.txt) also exercised the calculator on 440,536 inputs.

The replay uses `lake env leanchecker --verbose` on all the new library modules against their built imports. The inspection script uses Python 3.10 or later and a C++17 compiler. The optional `--node` adds a JavaScript comparison for the offline viewer. It requires Node.js. The inspection regenerates the data and the Lean files in memory, compares them with the committed sources, checks the table against Lean output and exercises both sides of all four new cutoffs. The numbered modules are generated from the stored vertices, so none of these commands needs a numerical optimizer. For a cached checkout, the main entry points are

```sh
lake build
lake env lean OddInfiniteTests.lean
lake env lean --run ExportInfinite.lean 380 6
lake env lean --run ExportInfinite.lean 3262 7
lake env lean --run ExportInfinite.lean 22746249319417 8
lake env lean --run ExportInfinite.lean 22746249319417 9
lake env lean --run ExportInfinite.lean 22746249319417 10
lake env lean --run ExportInfinite.lean 553313207425537 9
lake env lean --run ExportInfinite.lean 553313207425537 10
```

The seven calls should report `true`, `true`, `true`, `unevaluated`, `false`, `true` and `false`. A single rank argument gives its list of pending multipliers. With no arguments the program prints 1,018 JSON lines covering ranks 13 through 1024 and the six endpoints at the three subsequent changes. The symbolic description in `medium_pending` covers the intervening intervals. The [build and audit records](out/odd-v3/) include the logs for the replays.

### Optional discovery

The numerical experiments used NumPy 2.3.5, SciPy 1.17.0 and CVXOPT 1.3.3 with CHOLMOD. To try the searches again from `lean/`, choose unused output paths and run

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 tools/odd/search_mesh.py 6 172 28 384 2048 /tmp/try6.txt
python3 tools/odd/search_mesh.py 7 193 36 4096 2048 /tmp/try7.txt
python3 tools/odd/search_mesh.py 8 301 42 10000000 2048 /tmp/try8.txt --still
g++ -O3 -std=c++17 tools/odd/mesh_relax.cpp -o /tmp/relax
/tmp/relax --lower < /tmp/try6.txt > /tmp/expanded6.txt
/tmp/relax --lower < /tmp/try7.txt > /tmp/expanded7.txt
/tmp/relax --still < /tmp/try8.txt > /tmp/expanded8.txt
```

The [three repeat runs](out/odd-v3/discovery-mesh.txt) reproduced all stored parameters and vertices after integer relaxation. Floating point iteration and rounding can change the vertices and the sufficient ranks, or miss a solution. In stationary mode the numerical rank argument is a placeholder. The program obtains the final rank from the rounded data. For 6 through 8, the three stored inputs to the integer phase are [packed6.txt](lean/tools/odd/packed6.txt), [packed7.txt](lean/tools/odd/packed7.txt) and [still8.txt](lean/tools/odd/still8.txt). Their first six integers are $t,N,U,R,b,L$ in that order. The remaining $N^2$ entries give vertex heights in row order.

A possible next step is to reduce $U$ before regenerating the corrections. With the same heights, replacing the third header entry by 24 for 6 and by 26 for 7 and rerunning `mesh_relax.cpp` with `--lower` gave candidate ranks 305 and 2069 respectively. These experiments have no Lean verification. All theorems and counts here use 380 and 3262.

For 9, the checked input is the adaptive height file. Reproduce the separate integer tests and compare the regenerated Lean sources without a solver by running

```sh
python3 tools/odd/adaptive_data.py --check
```

To try the adaptive search from scratch, use the same numerical libraries and single-threaded BLAS settings as above. The search uses a cap of 46 and a floor of 0.49. The integer certificate tightens these to 36 and $33423/65536$ respectively. The [search program](lean/tools/odd/search_adaptive.py) builds [the six-step separation program](lean/tools/odd/adaptive_cuts.cpp) and writes a candidate to an unused path.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 tools/odd/search_adaptive.py /tmp/candidate9.txt
g++ -O3 -std=c++17 tools/odd/adaptive9.cpp -o /tmp/check9
/tmp/check9 < /tmp/candidate9.txt
cmp tools/odd/adaptive9.txt /tmp/candidate9.txt
```

Here the [repeat run](out/odd-v3/discovery-nine.txt) reproduced all 79,867 records byte for byte. On a different installation the numerical trajectory can differ. The exact proofs use the committed data. Replay checks the generated terms against the installed imports. The build script suppresses the many repeated legacy module import warnings in the Lake output. The logs keep build summaries and the full dependency reports.
