# Erdős 612(ii) · v17

This work starts from [v16](PART-II-V16.md), commit `935bf67972afba4a3859191be579099d6095c799`. It leaves part (i) and the earlier proofs intact. The classification is incomplete. No independent review of v17 is claimed.

## Results and status

For integers $r\ge2$ and $t\ge1$, put $d=t(3r-1)$. Write $B(r,t)$ for the existence of a constant $C$ such that every finite simple connected $K_{2r+1}$-free graph $G$ of **minimum degree exactly $d$** satisfies
$$
 \operatorname{diam}(G)\le \frac{3r-1}{r}\frac{|V(G)|}{d}+C .
$$
This is the coefficient in [the original question, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf). [OddCross](lean/OddCross.lean) quantifies the constant before the graph in `Cross.original` and `Cross.original9`. The two eventual versions use the established equivalence for sufficiently large orders.

Two integer-checked surfaces give positive answers for $t=8,r\ge193$ and $t=9,r\ge3000$. The kernel proves the implications from the respective surface conditions, including all fixed-rank inequalities, endpoint payments and cancellations. **The concrete surface hypotheses are discharged externally.** Neither surface is an axiom, and neither JSON file is being presented as a Lean proof. There are also 642 older external C11 entries.

On the fixed 6,906,875 positions of v10 the new [reader](lean/Odd/CrossQuery.lean) and [inventory](out/odd-v17/intervals.csv) give the following disjoint counts. All evaluated entries in this domain are positive.

| $t$ | v10 ranks | Unconditional Lean | C11 external | New surface external | Unevaluated |
|---|---|---:|---:|---:|---:|
| 6 | 19–80 | 13 | 49 | 0 | 0 |
| 7 | 19–278 | 5 | 255 | 0 | 0 |
| 8 | 19–462871 | 451444 | 169 | 11240 | 0 |
| 9 | 19–6443718 | 6343743 | 169 | 96981 | 2807 |
| **Total** | | **6795205** | **642** | **108221** | **2807** |

The 108,221 new entries are exactly $193\le r\le11432$ at 8 and $3000\le r\le99980$ at 9. **Only $t=9,193\le r\le2999$ remains unevaluated.** In all, 111,670 v10 positions lack unconditional kernel proofs. C11 covers $32\ldots80$ at 6, $24\ldots278$ at 7 and $24\ldots192$ at 8 and 9. The inherited C11 manifest is unchanged. Individual C11 payloads beyond those already in the repository are regenerated as described in [v15](PART-II-V15.md). This run did not regenerate them.

The following rule remains necessary for all admissible pairs. Its sufficiency is proved in Lean outside the 111,670 positions above and supported by exact external checks at 108,863 of those positions.

~~~text
r = 2 or t ≤ 9 or (t = 10 and (r ≤ 9 or r = 12))
or (t = 11 and r ≤ 15) or (r ≤ 7 and t ≤ 13) or (r ≤ 6 and t ≤ 14)
or (r ≤ 4 and t ≤ 16) or (r ≤ 3 and t ≤ 21).
~~~

In particular no monotonicity of the rule in $t$ was used. The existing fixed-pair decision theorem remains available, independently of this inventory.

## A boundary term for arbitrary cycles

By `Scalar.width_iff` a failure has a periodic word of widths $a_i$ and positive excesses $u_i$ with mass below $rtn$ in a period of length $n$. We need only the following necessary conditions on a five-width window $(L,x,y,z,R)$ with central excesses $p,q,w$.

$$
 L+x+y=d+p,\quad x+y+z=d+q,\quad y+z+R=d+w,\qquad
 xq+yp\le2rpq,\quad yw+zq\le2rqw .
$$

Write $g_x=r-x/p$, $h(x,p;y)=p g_x^2+(2(x+y)-d)g_x$, and $E(x,y)=h(x,p;y)+h(y,q;x)$. [CrossBond](lean/Odd/CrossBond.lean) expresses the earlier `Scalar.charge` by its oriented halves. The halves at a width $y$ sum to $2(r+1)(rq-y)$, and $E(x,y)\ge0$ if $2(x+y)\ge d$. The earlier identity `Word.account` sums all $E$ to
$$
 2(r+1)(3r-1)\Big(\sum_i a_i-rtn\Big).
$$

Select edges $(a,b)$ by the following symmetric tests.

* At 8 select $2(a+b)<d$.
* At 9 select $a+b+77<14r$, $2a+b<d$ and $a+2b<d$ together.

Both tests include every light edge in their stated rank ranges. Selected edges are at distance at least three. In particular selection forces the third width of an adjacent triple to exceed either selected width. This also excludes another selected edge at distance two. [CrossCycle](lean/Odd/CrossCycle.lean) and [CrossNineCycle](lean/Odd/CrossNineCycle.lean) verify spacing and the accounting even for short periods.

In a window, write $I$ for selection of $(L,x)$ and $O$ for selection of $(z,R)$. Collect $h(x,p;L)$ if $I$, and $h(z,w;R)$ if $O$. Collect $E(x,y)$ if $I$, otherwise half of it if $O$. Collect $E(y,z)$ if $O$, otherwise half of it if $I$. Call the total $J$.

A selected edge contributes its two halves exactly once. An unselected edge adjacent to a selected edge contributes exactly once, since spacing precludes a competing half-share. Each remaining edge is nonnegative and contributes at most two half-shares. Thus $\sum J\le\sum E$. The goal at every window is
$$
 F(R,z)-F(x,L)\le J.
$$
The endpoints telescope under the shift by three. This works over all residues together and requires no decomposition into v16 passages, no ordering of the widths, and no equal initial or final widths.

If both cuts are selected then
$$
 J=2(r+1)[r(p+q+w-3t)+t-q].
$$
If neither is selected the price vanishes at both. With only the outgoing cut selected the payment is
$$
 E(x,y)/2+h(y,q;z)+2(r+1)(rw-z).
$$
The incoming case is its reflection. Define the reach $l$ at $(a,b)$ to be $d/2-a-b$ at 8 and
$$
 \min\{14r-77-a-b,\ (d-2a-b)/2,\ (d-a-2b)/2\}
$$
at 9. A price of absolute value at most $(r+1)r[l-60]_+/4$ suffices at each such end. Here $[u]_+=\max(u,0)$. The proofs are [CrossEnd](lean/Odd/CrossEnd.lean) and [CrossNineEnd](lean/Odd/CrossNineEnd.lean).

To see why the enlargement works, put $l_0=y-w-d/2$. In the second test, the outgoing cut and failure of the incoming cut give $13r+w+68<y$, $2y\le d+2p$, $w\le p+q$ or $w+q\le2p$, and $l\le p+q$. If $p+q\ge60$, the payment is at least $(p+q)r^2/2-r(d+q)-r^2-2rp$, enough for the stated price. Otherwise it suffices to show nonnegativity. The payment dominates
$$
 p g_x^2/2+qg_y^2+2l_0g_y+2w(g_y+g_z).
$$
The middle two terms have nonnegative sum by splitting at $q=13,14$. For the first test at 8 the exceptional central cap $q=12$ uses the extra joint gap, as proved by `Cross.End.near`. The two proofs do not assume that $l_0$ is positive in the enlarged region.

## Why the first test cannot simply be reused at 9

[CrossLimit](lean/Odd/CrossLimit.lean), [CrossScale](lean/Odd/CrossScale.lean) and [CrossWalk](lean/Odd/CrossWalk.lean) give a fixed-rank obstruction. Let $m\ge1$, $r=5000m$, $t=9$. Even if the two-light-cut inequality is tested only on windows admitting a six-layer completion at that rank, every such price satisfies
$$
 F(63659m-5,3841m-5)-F(3841m-5,63659m-5)
 \ \ge\ 4(r+1)m(r+19939)>0.
$$
The first test requires both values to vanish since the reach is $11/2$. No refinement of a surface satisfying that size bound can help at these ranks.

The data consist of 26 runs. A step takes $(x,L)$ to $(x+w-q,L+q-p)$, for a total of $3998m$ steps ending on the diagonal. The runs use a common rank and admit two units of rounding slack in the pair inequalities. `Limit.Clear.real` applies the exact `Port.realize` construction in both orientations. Summing the two price inequalities over the runs gives the bound without any skew-symmetry assumption. `Cross.separation` combines this obstruction with the old graph theorem for every $m\ge20$.

The supplemental [word replay](lean/tools/odd/cross/walk.py) at $m=1,2,19$ checks the full concatenation externally. Reflect the half-path of triples, add the exterior width $3841m-5$ on both ends and close with a layer of width $2d$. All cyclic contact tests pass. At $m=1$ the half-path transfer cost inside the brackets is $-24939$, its mass excess is **positive** $19939$, and the padded word of length $23991$ has excess $182532$. This is an obstruction to a particular payment rule. It gives no graph counterexample. Carrying price through the larger region removes that forced zero.

## From the integer files to the two surface hypotheses

This section specifies the external part of the proof. [CrossGate](lean/Odd/CrossGate.lean) and [CrossNineGate](lean/Odd/CrossNineGate.lean) prove the gate implications. [CrossTrace](lean/Odd/CrossTrace.lean) and [CrossNineTrace](lean/Odd/CrossNineTrace.lean) prove the segment summation. The actual polygon subdivisions and the numerical tests on their faces are outside Lean.

Put $c=r-1/3$, $R_0=193$ at 8 or $3000$ at 9, and $H=3R_0-1$. Use $F(a,b)=2(r+1)rcP(a/c,b/c)$. The segment from $(x,L)/c$ to $(R,z)/c$ has direction $(w-q,q-p)/c$. At every point $(U,V)$ of it, write $A=U+V+2q-3t$, $S=p+w$. Both cuts selected imply $q\ge6$ and $S\ne q$ or $2q>3t$. Three closed half-planes are necessary.
$$
\begin{aligned}
 H(pA-qU)+\max(0,p(2q-3p),2pq-3q^2+3w(q-p))&\ge0,\\
 H(wA-qV)+\max(0,w(2q-3w),2wq-3q^2+3p(q-w))&\ge0,\\
 H(SA-q(U+V))+\max(0,3(q-S)(p-q)-Sq,3(q-S)(w-q)-Sq)&\ge0 .
\end{aligned}
$$
The third inequality adds the two exact errors before bounding them at the endpoints. On a face with gradient $(a,b)$ touching this intersection require
$$
 R_0\,[p+q+w-3t-a(w-q)-b(q-p)]\ \ge\ [q-t]_+.
$$
Outside the polygon zero slope is sufficient for $U+V\ge23/2$ at 8 or $U+V\ge66/5$ at 9. Indeed if $p+q+w\le3t$ the pair bounds and the two cuts force both unscaled endpoint sums to be at most $11r$ or $13r$ respectively. The other costs are nonnegative. This is the role of the two `narrow` and `outside` theorems.

The data [surface8](lean/tools/odd/cross/surface8.json) and [surface9](lean/tools/odd/cross/surface9.json) give coordinates and heights in units of $10^{-11}$. The following checks supply a witness for each `Surface`.

1. Work in $U\ge V\ge0$. Every triangle has positive orientation. Interior edges occur with opposite orientations and the boundary is one circuit along the axis, an outer arc of strictly increasing polar angle, and the diagonal back to the origin. Every outer edge meets the stated exterior sum bound along its entire length by affinity. The second checker also rules out proper edge crossings and vertices in the interior of edges. For a point off the edges, the sum of oriented triangle boundary winding numbers equals the winding number of the outer circuit because interior edges cancel. All terms are nonnegative, so the interior is covered exactly once. Closure gives the entire polygon. The unique height at each vertex gives equal affine restrictions along each shared edge.
2. Interpolate on the triangles, extend by zero beyond the outer arc, then reflect by $P(U,V)=-P(V,U)$. Both the diagonal and the outer arc have zero height. The gradient on the reflection is $(-b,-a)$ and the gates exchange $p,w$, proved by both `Slope.reflect` theorems. At 8 the vertices satisfy $8|P|\le292/25-U-V$. At 9 they satisfy the three affine bounds obtained by subtracting respectively $U+V,U+V/2,U/2+V$ from $14-133/3000,27/2-61/3000,27/2-61/3000$. The second is stronger than the third on this sector. The inequalities extend by convexity of absolute value. [CrossSurface](lean/Odd/CrossSurface.lean) and [CrossNineSurface](lean/Odd/CrossNineSurface.lean) convert them to the absolute price bounds.
3. For each face let $D$ be its positive determinant and $(g,h)=D(a,b)$. The three coefficients in the slope test are $D+h,D+g-h,D-g$. They are nonnegative and $R_0(D+g-h)\ge D$, so the test is monotone even with the positive-part fee. With cutoff $M=50$ or $60$, checking $(M,6,1),(1,M,1),(1,6,M)$ covers the entire tail. For the lower box, every triple failing the numerical slope bound must have empty intersection with the three closed half-planes in the triangle. [verify.py](lean/tools/odd/cross/verify.py) uses monotone ranges and checks barycentric vertices of the intersection. Any nonempty compact polygon, including a point or a segment, has an extreme point at two independent active constraints in the affine plane. [recheck.py](lean/tools/odd/cross/recheck.py) scans the whole box and clips the remaining polygons over the rationals. A tangency is retained by both tests.
4. Subdivide any rational segment at the finite set of boundary intersections, including endpoints of collinear overlaps. On each closed subsegment choose an incident affine face or the zero exterior. The slope test holds also at its left endpoint. Degenerate segments have zero increment. Applying `Trace.piece` and `Trace.join` provides the exact finite trace required by Lean. No density or strict-interior assumption is needed.

| $t$ | Vertices | Faces | Face/triple combinations before pruning | Failed slopes before gates | Final polygon tests | Nonempty |
|---|---:|---:|---:|---:|---:|---:|
| 8 | 617 | 1189 | 125610716 | 960094 | 11 | 0 |
| 9 | 981 | 1903 | 357714522 | 2535839 | 11 | 0 |

## Reproduction and limits

From `lean/` with the pinned Lean and Mathlib, Python 3.10+ and a C++17 compiler for the inherited inputs, run the following. On a fresh checkout first obtain the Mathlib cache with `lake exe cache get`.

~~~sh
bash tools/odd/build-v17.sh
bash tools/odd/audit-v17.sh
bash tools/odd/replay-v17.sh
python3 tools/odd/cross/query.py 193 8
python3 tools/odd/cross/query.py 2999 9
python3 tools/odd/cross/query.py 3000 --d 80991
python3 tools/odd/cross/negative.py
python3 tools/odd/cross/limit.py
python3 tools/odd/cross/walk.py
node tools/odd/cross/check_ui.mjs
~~~

The build script runs `lake build` followed by `lake build OddCross`. The audit checks the bit planes and both surfaces, then runs the [axiom inspection](lean/OddCrossTests.lean). The replay runs `leanchecker` on the v17 modules. The Node 18+ page test is optional. [Offline page](out/odd-v17/consulta.html) and [manifest](out/odd-v17/catalog.json) preserve the v10 indices. The bit planes describe the answers and evidence, without constituting mathematical certificates.

The optional heuristic search uses NumPy 2.3.5, SciPy 1.17.0, HiGHS and g++. Run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 tools/odd/cross/propose.py /tmp/new-cross-proposal` with a fresh output directory. It solves for common vertex heights, uses the dual to split edges along active constraints, then adjusts an outer strip for the second rank target. The floating-point search can vary with platform. The integer tests on the supplied data do not depend on it. The two external verifiers use only the Python standard library. The second is slower because it scans the complete finite box.

The fixed second surface cannot simply be applied to every smaller rank. [limit.py](lean/tools/odd/cross/limit.py) evaluates the interior of face 930 at rank 2500 and widths $(32395,2449)$. The reach is 79, but $8c|P|>19$. Even the continuous first-strip test for these same heights requires $r\ge2964$ by approaching the zero-height vertex 69 from the interior of that face. This limits the present data, without proving any negative graph case. For the remaining interval, natural candidates are a sharper endpoint payment retaining the actual cap slack, and the use of correlated errors on bounded rank intervals instead of bounding all three by their infinite-range maxima. Kernel validation of the concrete surfaces additionally needs a checked geometric subdivision and finite slope verifier.

For earlier work on repeatable layers and searches see [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626). See also [Kitamura](https://github.com/KitaKen1/erdos-612-lean) for rank two and [Chen–Chen](https://arxiv.org/abs/2609.03346) for large degrees. This update uses the repository's existing reduction and makes no priority claim for those antecedents.

## Local evidence

The [incremental build](out/odd-v17/build.txt) completed both targets with cached dependencies. [Audit](out/odd-v17/audit.txt) records the two external checks, 91 transitive axiom reports restricted to the standard Lean axioms, and 15 kernel examples. [Replay](out/odd-v17/replay.txt) lists all 20 new proof modules. [Controls](out/odd-v17/controls.txt) includes the mutation tests, numerical limit, padded words, page/CSV comparison on every v10 index, and query samples. The [optional search](out/odd-v17/search.txt) reproduced both supplied data objects, including their heights and faces.
