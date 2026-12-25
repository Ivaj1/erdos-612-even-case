# Erdős 612(ii) · v11 inventory

Astra Max generated these part (ii) results and supplied the verification logs. The reader and metadata identify the [public v10 base](PART-II-V10.md).

## What has been computed

There were 6,906,875 undecided inputs in the v10 table. The new table records **6,653,936 positives** and **252,939 unknowns**. **16** positives have new unconditional Lean proofs. **6,653,920** more have integer certificates checked outside Lean. The latter count excludes the 16 overlaps. There are no newly certified negative instances. The full classification remains open.

| $t$ | Original $r$ | New kernel positives | Other individual checks | Interval checks | Unknown $r$ | Unknown count |
|---:|---|---|---|---|---|---:|
| 6 | 19–80 | 19–30 | 31–80 | — | — | 0 |
| 7 | 19–278 | 19–22 | 23–278 | — | — | 0 |
| 8 | 19–462,871 | — | 19–96 | 25,255–462,871 | 97–25,254 | 25,158 |
| 9 | 19–6,443,718 | — | 19–96 | 227,878–6,443,718 | 97–227,877 | 227,781 |

For $t=6$ and $t=7$ the computational coverage is complete. Of the 322 previously pending pairs in these columns, 306 still rely on external checks. Lean proves the sufficiency of the certificate conditions. It has not checked the external data for those 306 pairs or the external entries at $t=8,9$.

The two interval implications continue indefinitely. Only their intersections with the original inventory are counted. In particular the kernel frontier is still **6,906,859** pairs. [CatalogInventory](lean/Odd/CatalogInventory.lean) proves both counts, the subset relations and the index bijection. Cardinalities alone say nothing about the correctness of the external computations.

### Statement and remaining conjecture

For integers $r\ge2,t\ge1$, put $d=t(3r-1)$. For every connected finite simple graph with **minimum degree exactly $d$** and no $K_{2r+1}$, the assertion is
$$\operatorname{diam} G\le\frac{3r-1}{r}\frac{|V(G)|}{d}+C_{r,d}.$$
The definitions [Claim](lean/Odd/States.lean) and [Eventual](lean/Odd/Eventual.lean) cover all orders and sufficiently large orders respectively. The new [graph interface](lean/OddCatalog.lean) keeps the original quantifiers. `Catalog.original` and `Catalog.asymptotic` are unconditional outside `Catalog.waiting`. `Catalog.with_certificate` exposes the witness obligation for externally evaluated entries.

The [necessary rule](lean/Odd/ExplicitRule.lean) below is sufficient on the proven domain. Sufficiency on every unknown input remains a conjecture. An answer outside the v10 inventory uses the existing proof.

| Rank | Positive multipliers according to the rule |
|---|---|
| 2 | all |
| 3 | through 21 |
| 4 | through 16 |
| 5–6 | through 14 |
| 7 | through 13 |
| 8–9 and 12 | through 11 |
| 10–11 and 13–15 | through 9, also 11 |
| at least 16 | through 9 |

The entries at $t=10,11$ show why interpolating a gap from its endpoints would be unsafe. Neither a failed potential search nor a cycle in the relaxation is taken as a graph counterexample. A negative result would need the exact five-width conditions of `Scalar.width_iff` or an independent graph construction.

## Using the table

[The offline page](out/odd-v11/consulta.html) uses just the ten intervals, validates divisibility in degree mode and operates on arbitrary-size integers. The [Python reader](lean/tools/odd/catalog/query.py) uses the bit files. From `lean/` run

~~~sh
python3 tools/odd/catalog/query.py 278 7
python3 tools/odd/catalog/query.py 278 --d 5831
python3 tools/odd/catalog/query.py 97 9
python3 tools/odd/catalog/query.py 227878 9
python3 tools/odd/catalog/query.py --check
node tools/odd/catalog/check_ui.mjs
~~~

The last command optionally checks the JavaScript logic against the CSV with Node 18+. In the [standalone table archive](out/odd-v11/tabla-v11.zip) use `python3 query.py` from the extracted directory. JSON `null` means unknown. Kernel results outside the universe have a null index and an explicit Boolean value.

[Metadata](out/odd-v11/catalog.json) and [intervals](out/odd-v11/intervals.csv) accompany three 863,360-byte planes. For $t=6,7,8,9$ the zero-based offsets are $0,62,322,463175$. Add $r-19$ within the stated bounds. Index $i$ uses bit $i\bmod8$ of byte $\lfloor i/8\rfloor$, least significant bit first. Padding is zero. Always read `known.bits` first. When clear, ignore `positive.bits`. When set, `positive.bits` gives the truth value. `kernel.bits` marks the unconditional subset. The known and positive planes currently agree because every new answer is positive. `--check` compares each byte against the interval encoding, checks SHA-256 digests, validates the individual manifest and exercises the exceptional ranks. `--write` only rebuilds the representation.

## Certificates and proofs

All three proofs start from the necessary consequences of an exact deficient word. Consecutive positive widths $x,y,z$ and excesses $u,w$ satisfy
$$x+y+z=d+w,\qquad xw+yu\le 2ruw.$$
A potential law $P(x,y,u)+Kt\le P(y,z,w)+Kw$ for $K>0$ telescopes around a period. This contradicts $\sum u_i<tn$ by `Phase.deficit`. The pair relaxation is used in one direction only.

### Kernel check of two rank intervals

[BandProof](lean/Odd/BandProof.lean) projects prefix sums to a common rank $s$, using the v10 exact remainder identity. With projected triple sum $v$, write $m=v-3st$ and $\delta=w-t$. Every actual transition satisfies $|rm-s\delta|<r$. For $a\le r\le b$ we retain the strict filter
$$\min(a(m-1),b(m-1))<s\delta<\max(a(m+1),b(m+1)).$$
It is safe to include additional edges. The packed verifier checks the remaining transfers in three phases. The two tables use $(s,t,a,b)=(30,6,19,30)$ and $(28,7,19,22)$. All rows are reduced with `decide +kernel`. [BandCases](lean/Odd/BandCases.lean) gives the two unqualified graph claims. These proofs have no external premise.

### C11 individual certificates

Write $T=3rt$, $R=d+U$. [Catalog](lean/Odd/Catalog.lean) takes a height $H$ on the square torus of side $T$ and bounded corrections $G$. Require
$$H(x,y)=H(y,-x-y),\qquad H(x,y)+L\le H(x,y+1)+K.$$
Use $P=H+G$ with $G$ nonincreasing in $u\ge1$, bounded by $(U-t)L$, zero at and above $U$ and outside $x+y\le R$. If $w\ge U$, the cyclic identity and $w-t$ one-step estimates cover the entire correction. For $w<U$ the pair constraint forces $y<2rw$. Only the smallest allowed predecessor $p=\lceil xw/(2rw-y)\rceil$ is needed. Check the potential law with $u=\min(p,U)$ for every positive $x,y,z$ with the given sum. The inequality is closed, including exact divisibility.

The solver interpolates earlier heights and uses a queue to propagate increases. The checker [check.hpp](lean/tools/odd/catalog/check.hpp) ignores how the labels were found. Each successful run scans every required entry before recording a row. [Catalog.graph](lean/Odd/Catalog.lean) proves the implication from `Valid`. The 478 individual runs use $(U,K,L)=(24,12,6),(26,12,7),(39,8,4),(39,8,4)$ respectively. Sixteen have a separate kernel proof by the preceding method.

[The individual manifest](out/odd-v11/certificates.csv) gives every parameter, count, measured time and deterministic fingerprint. The fingerprints are regression aids. The proof check is the integer scan. Four compressed samples are included. Other arrays are regenerated on demand to avoid storing very large raw tables. The binary format is an ASCII header `C11 r t U K L` and LF, then $T^2$ little-endian four-byte heights in row-major order, then $U$ bytes per pair $0\le x\le R,0\le y\le R-x$ in lexicographic order, starting at excess 1. The [standalone reader](lean/tools/odd/catalog/recheck.cpp) takes $r,t$ as arguments and reads the raw certificate on stdin.

### L11 coupled endpoint certificates

The main gain comes from pairing the two unmatched ends of the **same translated row**. This needs a different system of label inequalities. The height surface stays fixed. There is no presumption that labels agree across boundaries.

Use the geometry of [v8](PART-II-V8.md) and [v9](PART-II-V9.md). Let $N=2848$, $K_0=8544$, $R=NJ$, $A=3R^2+3R+1$, $k=N|\delta|$, $C=C_w$ the existing `Joint.Spec.credit`. A row of length $n$ has $k\le n$. In oriented order write $X_i$ for the incoming correction, $Y_i$ for the outgoing correction before displacement, $F_i$ for the interpolated height including its linear part, $I_i$ for the signed triangle index and $Z_i=F_i+292944 I_i$. The actual outgoing term is $Y_{i+k}$. For the unchanged local transfer the tick lemma yields
$$K_0(X_i-Y_i+C)\le k\Delta Z_i.$$
For $i<k$ impose just one additional comparison
$$K_0(X_i-Y_{n+i}+C-M_w)\le k\min(\Delta Z_i,\Delta Z_{n+i}).$$
[LinkRow](lean/Odd/LinkRow.lean) proves the cancellation. For each cut $j<k$, use the far derivative for $i<j$ and the near derivative for $j\le i<k$. The interior $k\le i<n$ fills the gap. This gives $k(Z_{n+j}-Z_j)$ on the right. Average over $j$, slide the window, and use $I_{n+j}-I_j\le2$. The whole row with its credit costs at most
$$k(K_0 M_w+585888).$$
The zero-shift case is included. [LinkEdge](lean/Odd/LinkEdge.lean) and [LinkLine](lean/Odd/LinkLine.lean) derive the comparison from an actual source and a target in the same chart row, at directed index distance 0, 1 or 2. Both endpoint slopes must work. The far point belongs to the translated domain because it is the target of the step at $n+i-k$. No continuity of corrections is required.

The signed adjustment $b$ enters the toll for $\delta\ne0$ as
$$M_w=\left\lfloor\frac{3J(C_w+b\delta)}{2|\delta|}\right\rfloor-69,\qquad \beta=K_0 A b.$$
It shifts budget towards positive steps while changing the coefficient in the telescoping inequality. [LinkPlans](lean/Odd/LinkPlans.lean) checks the exact funding condition
$$(2R+1)k(K_0M_w+585888)\le A K_0 C_w+\beta\delta$$
for $1\le w<36$, the positive coefficient, and the full `Hex.Safe` conditions including the closed masks and boundary shift. Steps $w\ge36$ are covered by `Hex.point`.

| $t$ | $J$ | $b$ | offset | first $r$ | oriented leaves | fine triangles | local checks | coupled checks |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 88 | 235 | 346 | 25,255 | 450,562 | 8,111,104 | 255,420,654 | 744,384,096 |
| 9 | 590 | 22 | 1,849 | 227,878 | 546,070 | 8,111,104 | 251,372,630 | 732,246,514 |

[LinkTest](lean/Odd/LinkTest.lean) defines a finite decidable predicate over all row indices, shifts and admitted pairs. [LinkIntervals](lean/Odd/LinkIntervals.lean) fixes the original Lean surfaces and proves the conditional results `Link.from8` and `Link.from9`. The two new arrays are **checked externally**. The [integer checker](lean/tools/odd/catalog/linkcheck.cpp) is separate from [the generator](lean/tools/odd/catalog/linkmake.cpp). It expands each certificate, verifies coverage and disjointness, reconstructs all vertical slopes and predecessor addresses, checks the correction bounds and monotonicity and visits every relevant destination for the first admitted predecessor. Since the corrections decrease in that argument, this suffices for every admitted predecessor, including the unrestricted cap at 36. The vertex exporter checks the packed surface against the actual `JointT8Vertices.lean` and `JointT9Vertices.lean` source before exposing its rows. The finite checker in Lean uses the full quantifiers directly.

An L11 file after XZ decompression starts with `L11 t J m` and LF. Each of the $m$ records contains the current and preceding lower vertex coordinates as two unsigned 16-bit words, leaf size and orientation as two bytes, and 35 unsigned 24-bit corrections. All integers are little endian. Excess 36 and off-domain corrections are zero. The remaining lower coordinate is $2848-i-j-h(1+s)$ for size $h$ and orientation $s$. The fine addresses in each record are specified by the loops in the checker.

## Cost and limitations

The [baseline](out/odd-v11/baseline.csv) for `pair_scan.cpp` at $(100,7)$ used cap 132, 300,851,849 checks, 16.924 seconds and a cumulative child peak of 663,448 KiB. C11 at the same input used cap 26, 48,748,590 checks and 0.860 + 0.594 seconds for construction and verification. At $(278,7)$ it used 375,393,275 checks, 13.134 + 13.235 seconds and 582,515,262 bytes for raw arrays. These are measurements from the four-core, 16 GiB cloud environment with concurrent work. Timings are load-dependent. The two methods check different sufficient conditions. All individual C11 runs together scanned 42,302,981,467 transfers.

Verification per rank is $O(T^2 U)$ and the queue time depends on the data. Raw storage alone is $4T^2+U(R+1)(R+2)/2$ bytes before search scratch space. At $(227877,9)$ this formula gives 889,610,842,195,959 bytes. The executable explicitly rejects unsupported dimensions. At that scale individual enumeration is infeasible here.

Without the signed adjustment the coupled search gave first ranks 52,217 and 458,202. A finer trial assigned a separate label to each of the 8,111,104 unit triangles at $t=9$ with zero adjustment. At reaches 450, 800 and 1150 the propagation exceeded the correction budget. Changing the signed adjustment made a smaller reach possible even on the coarser leaves. These experiments are diagnostics only. The checked starting ranks are sufficient and have no optimality claim.

For these two fixed charts and plans the [binding scalar gates](lean/tools/odd/catalog/gates.py) are the closed pair masks for $(u,w)=(1,3)$ and $(2,4)$ respectively, up to symmetry. The row-span tests alone start at 25,143 and 128,198. Relaxing the masks would require a new check of every affected transfer. The remaining gap calls for a stronger transfer or another interval argument. A concrete next test is to restrict each neighbouring endpoint to pairs simultaneously admitted by the actual source and the shifted target, using the fifth width before relaxation. This would require a proof of the stronger joint restrictions and a revised local checker. For kernel completion the largest outstanding task is a compact proof of the L11 array conditions. Checking the local predicate on a compressed tree together with its two adjacent boundary strips would avoid expanding billions of Lean statements. The table leaves all unsupported inputs blank.

## Reproduction

Use the pinned Lean 4.37.1 project with its Mathlib cache, Python 3.10+ and a C++17 compiler. From `lean/` run

~~~sh
lake build
bash tools/odd/audit-v11.sh
bash tools/odd/replay-v11.sh
python3 tools/odd/catalog/reproduce.py --links
python3 tools/odd/catalog/reproduce.py --block 7 278 278
python3 tools/odd/catalog/reproduce.py --row 80 6 --emit /tmp/r80-t6.c11
python3 tools/odd/catalog/benchmark.py
python3 tools/odd/catalog/gates.py
~~~

Use a new filename for `--emit`. `bash tools/odd/audit-v11.sh --all` also regenerates all 478 individual rows and both L11 files, comparing the deterministic fields. The default audit regenerates the two Lean band sources and the four C11 samples, checks 12 damaged inputs, verifies both full L11 arrays and the table, and checks the axiom reports. The [build log](out/odd-v11/build.txt) is incremental and suppresses repeated legacy import messages. The [replay](out/odd-v11/replay.txt) combines the two large data-module runs with the other new modules. The [external log](out/odd-v11/external.txt) records L11 regeneration and endpoint checks. The complete individual generation is the manifest itself. A second full `--all` pass and a clean rebuild of historical dependencies were not run.

For future experiments `python3 tools/odd/catalog/extend.py 8 97 100 /tmp/probe8.csv` writes one checked row at a time and resumes a contiguous batch. Use a fresh, separate log. The search stops at a failure and never changes the release table. A failure leaves that row undecided.

The finite-word framework builds on [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626). The $r=2$ result is [Kitamura's](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b), with an independent build and bridge discussed in [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142). [Chen–Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) supplies earlier negative results for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, restricted here to admissible degrees. See [v6](PART-II-V6.md) through [v10](PART-II-V10.md) for earlier proofs and credits. No priority claim is intended.
