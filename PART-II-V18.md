# Erdős 612(ii) · v18

Parent [v17](PART-II-V17.md), commit `606228b1d12bca3c0dd5613a1e758d991c987a1d`. Only part (ii) is addressed. This is a computational result. **The explicit table is complete. Its Lean proof still has finite certificate obligations.**

## Statement and answer

Let $r\ge 2$, $t\ge 1$ be integers and put $d=t(3r-1)$. Write $B(r,t)$ for the existence of a constant $C$ such that every finite connected simple $K_{2r+1}$-free graph of minimum degree **exactly** $d$ satisfies
$$
\operatorname{diam}(G)\le\frac{3r-1}{r}\frac{|V(G)|}{d}+C .
$$
The constant can depend on $r,t$ and is quantified before the graph. See [the original problem, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf). [OddStrip](lean/OddStrip.lean) gives this statement and its equivalent version for sufficiently large orders, both conditional on the precise [certificate predicates](lean/Odd/StripQuery.lean).

Combining the Lean proofs with the external integer checks gives the following rule. Every admissible pair outside the right column has a negative answer. The negative direction is already unconditional in Lean.

| $r$ | All $t$ satisfying the bound |
|---|---|
| 2 | All positive integers |
| 3 | $t\le21$ |
| 4 | $t\le16$ |
| 5, 6 | $t\le14$ |
| 7 | $t\le13$ |
| 8, 9, 12 | $t\le11$ |
| 10, 11, 13, 14, 15 | $t\le9$ or $t=11$ |
| $r\ge16$ | $t\le9$ |

The five gaps at $t=10$ are intentional. [OddStripTests](lean/OddStripTests.lean) proves that the rows are exactly the earlier [rule](lean/Odd/ExplicitRule.lean).

### Evidence

The last 2,807 unevaluated pairs from v17 are all positive. For $t=9$ the new lattice calculation covers $193\ldots1599$ and a new surface covers $1600\ldots2999$. The surface works for all $r\ge1600$. Source labels retain earlier proofs for overlapping ranks.

| $t$ | v10 ranks | Unconditional kernel | External C11 | v17 surfaces | v18 blocks | v18 surface | Unknown |
|---|---|---:|---:|---:|---:|---:|---:|
| 6 | 19–80 | 13 | 49 | 0 | 0 | 0 | 0 |
| 7 | 19–278 | 5 | 255 | 0 | 0 | 0 | 0 |
| 8 | 19–462871 | 451444 | 169 | 11240 | 0 | 0 | 0 |
| 9 | 19–6443718 | 6343743 | 169 | 96981 | 1407 | 1400 | 0 |
| Total | | 6795205 | 642 | 108221 | 1407 | 1400 | 0 |

All 6,906,875 entries in this particular domain are true. The [offline reader](out/odd-v18/consulta.html) also answers queries outside the domain using the previously proved rule. The [catalog](out/odd-v18/catalog.json) identifies the separate bit planes and the evidence behind every [interval](out/odd-v18/intervals.csv).

Exactly **111,670** pairs lack an unconditional kernel proof in this inventory. The ranges are $32\le r\le80$ at 6, $24\le r\le278$ at 7, $24\le r\le11432$ at 8 and $24\le r\le99980$ at 9. For the 642 individual C11 entries the [historical manifest](out/odd-v18/certificates.csv) is unchanged. Those searches were not rerun here. See [v15](PART-II-V15.md) for reproduction and the storage estimates.

## Sharpening the endpoint payment

We use the exact reduction to cyclic words from `Scalar.width_iff`. A failure has deficient total mass. On a window $(L,x,y,z,R)$ of positive widths the positive excesses $p,q,w$ satisfy
$$
 L+x+y=d+p,\quad x+y+z=d+q,\quad y+z+R=d+w,
 \qquad xq+yp\le2rpq,\qquad yw+zq\le2rqw .
$$
The argument only uses these necessary constraints. The v16 six-layer realization criterion is unnecessary for this positive conclusion. A negative result from the relaxation alone would have required a separate realization argument.

Use [v17's accounting](PART-II-V17.md) with $t=9$ and replace the old cut by
$$
 \ell_r(i,j)=\min\{14r-9-i-j,(d-2i-j)/2,(d-i-2j)/2\}>0 .
$$
The cut includes every light edge and the same spacing and cancellation hold, proved anew in [StripCycle](lean/Odd/StripCycle.lean). A price $F$ must satisfy the size bound
$$
 |F(i,j)|\le (r+1)r [\ell_r(i,j)-17]_+/4.
$$
With both endpoints selected the required transfer is
$$
 F(R,z)-F(x,L)\le2(r+1)[r(p+q+w-27)+9-q].
$$
When neither is selected the price vanishes.

For an outgoing cut and no incoming cut put $g_x=r-x/p$, $g_y=r-y/q$, $g_z=r-z/w$ and $l_0=y-w-d/2$. [StripEnd](lean/Odd/StripEnd.lean) bounds the outgoing payment below by
$$
 p g_x^2/2+(3q/2+2w)g_y^2+2l_0g_y+2w(g_y+g_z).
$$
Failure of the incoming cut gives $\ell_r(R,z)\le\max(p,q)$. For $p+q\ge100$ the earlier coarse estimate $(p+q)r^2/2-r(d+q)-r^2-2rp$ suffices for $r\ge193$. For $p+q<100$ both $x,y\le14r$ and $13r+w<y\le d/2+p$. If $q\le13$ then $g_y\le0$ and $qg_y+2l_0\le0$. If $q\ge14$ then $g_y\ge1$ and $(q+2w)g_y+2l_0\ge0$. This leaves both square terms with coefficients $p/2,q/2$. Completing the square at $r/3$ proves
$$
 m(r-u/m)^2/2 \ge (r+1)r[m-17]_+/4 \qquad (0<m,\ 0\le u\le14r).
$$
Use the square for the larger excess. Reflection pays the other endpoint. This permits the price to be effective much closer to the boundary. [StripLocal](lean/Odd/StripLocal.lean) and [StripBlock](lean/Odd/StripBlock.lean) connect the inequalities to the graph statement.

## Whole lattice jumps over a rank interval

The decisive change at small ranks is to use the exact displacement, with one function on the **unscaled integer widths** throughout an interval $[a,b]$. Put $F_r=2(r+1)rG$, where $G=V/a$ for a signed integer array $V$. It is enough to use the lower endpoint in $8|G|\le[\ell_a-17]_+$, since reach is nondecreasing. Extend $G$ by zero outside the positive selected region for $b$.

The following bounds hold at every positive pair of coordinates, in units of $1/100$.

* The increments of $G$ in directions $(1,0)$ and $(0,-1)$ lie between $-43$ and $85$ in those units.
* The increment in direction $(-1,1)$ is at most $23$ in those units.

In checking the arrays it suffices to test neighbors inside the region. A step crossing its boundary has an inside endpoint of reach at most 1, hence both endpoint prices are zero. Axis points with a zero coordinate need only the size bound.

The actual displacement is $(w-q,q-p)$. Use as many diagonal steps as possible when $p,w\le q$. The resulting upper bound for 100 times the increment is
$$
 85([p-q]_++[w-q]_+)+43([q-p]_++[q-w]_+)
 -63\min([q-p]_+,[q-w]_+).
$$
The middle width forces $q\ge7$. This bound pays the transfer automatically if $p\ge110$, $w\ge110$ or $q\ge37$. See [StripSlope](lean/Odd/StripSlope.lean), including the exact integer proof of the tail.

Now fix $x,z,q$. Put $k=a$ for $q\le13$, $k=b$ otherwise. Then
$$
 2rq-y=(2q-27)r+x+z+9-q\le D=(2q-27)k+x+z+9-q .
$$
The left side is positive. Define
$$
 m=\max(1,q+1-z,\lceil xq/D\rceil),\qquad
 n=\max(1,q+1-x,\lceil zq/D\rceil).
$$
We have $m\le p$, $n\le w$. In addition $q\le13$ forces $p+w\ge28-q$ by [StripRange](lean/Odd/StripRange.lean). This last constraint prevents one source of incompatible ranks in the relaxation. With $T=m+n$ for $q\ge14$ and $T=\max(m+n,28-q)$ otherwise, test only
$$
 P\ge m,\quad W\ge n,\quad P+W=T,\quad P,W\le109 .
$$
Both reduced endpoints must be selected at $b$. There always exists such a choice below a relevant actual pair in the finite box, for example $P=\max(m,T-w)$ and $W=T-P$. Selection is preserved by decreasing a coordinate. The test is
$$
 V(x+W-q,z)-V(x,z+P-q)+[q-9]_+\le a(P+q+W-27).
$$
Increasing either reduced excess to its actual value costs at most $0.85$ per unit of $G$, and the available cost increases by 1. The fee at $a$ also pays the actual fee at $r$. [StripFront](lean/Odd/StripFront.lean) formalizes this reduction, including all positive-coordinate requirements.

### How to check the array without storing a list of moves

[grid.cpp](lean/tools/odd/strip/grid.cpp) uses rows indexed by the difference of the two arguments of $V$. For fixed $u=x-z$, $q$ and $j=z$, set $H=14b-10$, $d_b=27b-9$. All possible tests have
$$
 \max(1,1-u)\le j,\qquad
 2j\le H-u+q-1,\quad
 3j\le d_b-2-2u+q,\quad 3j\le d_b-2-u+q,\quad D>0.
$$
These bounds follow from the two selections and $P,W\ge1$. The search groups consecutive $j$ with constant minima. Every group is checked by affine inequalities at both ends. For $m<110$, $mD\ge xq$ and $m+z\ge q+1$. If $m>1$, the suffix on which $m-1$ meets the positivity bound must satisfy $(m-1)D<xq$ throughout. Testing both ends of that suffix suffices. For a truncated value 110 only the lower bound is needed. The symmetric tests apply to $n$.

For a fixed reduced pair the source row is $u+q-P$ at coordinate $j+P-q$ and the destination row is $u+W-q$ at coordinate $j$. Within a row the selected region is an integer interval. Intersect the two intervals, then check all remaining entries unless the three gradient bounds already pay. The implementation uses $\lfloor0.85a\rfloor,\lfloor0.43a\rfloor,\lfloor0.23a\rfloor$ in integer units. Equivalently, take the indicated diagonal steps and pay the remaining single-coordinate steps with the checked integer bounds.

A relaxation sweep in each order of the row index proposes prices. Its stopping rule has no role in the validity test. The read-only pass checks the size, each neighbor inequality and the reduced jumps. Text output can instead be fed to a separate process. The [second implementation](lean/tools/odd/strip/scalar.cpp) directly scans the entire finite predicate for small blocks, with no grouping or gradient shortcuts. At 193–195 it checked 3,680,728 prices and 101,637,497 inequalities. A corrupted price was rejected.

The 175 [intervals](out/odd-v18/blocks.csv) total 10,719,366,161 prices and 145,522,630,103 explicit comparisons after pruning. The largest uses 249,069,040 prices. Storing all arrays as 32-bit entries would consume 42,877,464,644 bytes. We provide a deterministic regenerating checker, the text interface and per-block counts. The counts alone are insufficient to establish the result. [StripIntervals](lean/Odd/StripIntervals.lean) verifies exact coverage and adjacency in the kernel.

## The new continuous surface

For $r\ge1600$ take $c=r-1/3$ and $F_r(i,j)=2(r+1)rcP(i/c,j/c)$. The [data](lean/tools/odd/strip/u1600.json) have 1,333 vertices and 2,608 faces. Use the three closed half-plane tests of [v17](PART-II-V17.md) at $t=9$, now with $R_0=1600$ and $H=4799$. On nonzero points in the sector require
$$
 8|P(U,V)|\le\min\{14-22/1600-U-V,
 27/2-171/16000-U-V/2,
 27/2-171/16000-U/2-V\}.
$$
The new reserve proves this sufficient. The [gate](lean/Odd/StripGate.lean), [segment](lean/Odd/StripTrace.lean) and [price](lean/Odd/StripSurface.lean) theorems use these constants. The exterior proof uses $U+V\ge66/5$ as in v17. Mirror the sector with the negative price. All diagonal and outer heights vanish. The same oriented boundary cancellation, affine interpolation, closed-face contacts and finite segment subdivision argument of v17 applies.

The two integer programs [verify](lean/tools/odd/strip/verify.py) and [recheck](lean/tools/odd/strip/recheck.py) agree. There are 490,236,192 face/triple combinations before pruning, 3,512,555 strict violations before the gates and 18 polygons requiring the final intersection test. None survives. The optional floating-point search reproduced the supplied object here. Search margins, duals and convergence have no evidentiary role.

The earlier local slope search was too restrictive at small ranks. Midpoint-only tests also lost margin on the meshes tried. Attempts with full continuous jumps and a cutting-plane LP were expensive and did not give usable margins at 193. These observations concern the searches. They do not prove impossibility of a different continuous certificate and imply no graph obstruction.

## Kernel validation and reproduction

[StripFaces](lean/Odd/StripFaces.lean) checks signed heights using a fixed positive offset, triangle orientation, the nonnegative coefficients of the affine tests and all three cutoff inequalities. The exact encoded face lists are checked by kernel reduction for [v17 at 8](lean/Odd/StripDataEight.lean), [v17 at 9](lean/Odd/StripDataNine.lean) and [v18 at 9](lean/Odd/StripDataMiddle.lean). The 5,700 faces carry all vertices of the three inputs. Coefficients computed with natural subtraction must sum to three times the determinant, so truncation of a negative coefficient cannot pass. The monotonicity theorem `Mesh.unbounded` propagates the cutoff tests to every larger triple. [encode.py](lean/tools/odd/strip/encode.py) checks that the Lean literals agree with the JSON and interval CSV.

The surface audits are partial. To obtain `Surface` from the concrete data in Lean, it remains to certify the bounded gate intersections and to construct a continuous affine trace from the triangulation, including seams and boundary vertices. The [lattice checker](lean/tools/odd/strip/grid.cpp) verifies the array data outside Lean. Kernel validation of those arrays would require a substantially more compact representation or a further structural reduction. The earlier individual C11 data would use about 129 GB in the current loader. No concrete data is added as an axiom. The proof of the complete formula is explicitly conditional on `Certificates` and the standard axiom report does not remove that condition.

From `lean/`, use the pinned toolchain and Mathlib cache. On a new checkout obtain the cache with `lake exe cache get`. Use Python 3.10+ and a C++17 compiler. The Node 18+ page test is optional.

~~~sh
bash tools/odd/build-v18.sh
bash tools/odd/audit-v18.sh
bash tools/odd/replay-v18.sh
python3 tools/odd/strip/blocks.py --all --jobs 2
bash tools/odd/strip/control.sh
node tools/odd/strip/check_ui.mjs
python3 tools/odd/strip/query.py 193 9
python3 tools/odd/strip/query.py 1600 9
python3 tools/odd/strip/query.py 3000 --d 80991
python3 tools/odd/strip/query.py 10 10
python3 tools/odd/strip/query.py 10 11
~~~

`--all` regenerates and checks the full lattice data. The audit alone verifies all range guards and the new surface and runs the Lean tests. For lower memory use one worker. The largest block has about 1 GB of raw prices plus row storage, moves and temporary space. Costs are per worker. To inspect one block use `python3 tools/odd/strip/blocks.py --rank 1599`. For a streaming round trip, use the following commands in Bash.

~~~sh
set -o pipefail
g++ -std=c++17 -O3 tools/odd/strip/grid.cpp -o /tmp/v18grid
/tmp/v18grid 193 195 --emit | /tmp/v18grid 193 195 --read
~~~

The text stream lists prices by increasing difference and then increasing second coordinate. The extra mode `--ranges` checks only the strip guards. See `tools/odd/strip/blocks.py --help`. The two bit planes for answers and the separate kernel plane each have 863,360 bytes. The last five high bits of the last byte are zero. `query.py --check` validates the manifests and reader. `query.py --write` regenerates the planes, interval CSV and catalog.

To reproduce the older inputs, also run the v17 surface checkers and the C11 blocks. Preserve the time and space requirements of [v15](PART-II-V15.md) and [v17](PART-II-V17.md).

~~~sh
python3 tools/odd/cross/verify.py
python3 tools/odd/cross/recheck.py
python3 tools/odd/weave/reproduce.py --block 6 32 80
python3 tools/odd/weave/reproduce.py --block 7 24 278
python3 tools/odd/weave/reproduce.py --block 8 24 192
python3 tools/odd/weave/reproduce.py --block 9 24 192
~~~

Optional search with NumPy, SciPy, HiGHS and g++ uses the v17 proposal generator's controls. The output directory must be new.

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 tools/odd/strip/propose.py /tmp/new-612-strip
~~~

For repeatable layers and finite searches see [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626). See [Kitamura](https://github.com/KitaKen1/erdos-612-lean) for rank two and [Chen–Chen](https://arxiv.org/abs/2609.03346) for sufficiently large degrees. The present table builds on the previous checkpoints. It makes no priority claim for earlier results and does not address the status of outside submissions.

## Local evidence

The [incremental build](out/odd-v18/build.txt) ran both Lake targets with cached dependencies. [Audit](out/odd-v18/audit.txt) records 69 transitive axiom reports restricted to the standard axioms and 28 kernel examples, including malformed data and the equivalence to the disjoint table. The [Lean replay](out/odd-v18/replay.txt) covers the new modules. The [full regeneration](out/odd-v18/regenerate.txt) is a second run through the block command, and [controls](out/odd-v18/controls.txt) include a separate first-block verifier, price corruption, a last-block rerun, an exhaustive CSV comparison against the offline page, and boundary queries. The [optional search](out/odd-v18/search.txt) reproduced the new surface. No clean rebuild of the historical dependencies or external peer review was performed for this checkpoint.
