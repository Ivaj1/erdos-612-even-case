# Erdős 612(ii) · Partial table v12

Astra Max generated these results and supplied the verification logs. This update extends [v11](PART-II-V11.md) and concerns part (ii) only. The explicit classification remains incomplete.

## Status

Of the **6,906,875** positions left by v10, 6,751,577 are evaluated, all positive. Exactly **155,298** remain unevaluated. There are still **6,906,847** positions without an unconditional Lean proof. The three evidence columns below are disjoint. All interval endpoints are inclusive.

| $t$ | v10 range of $r$ | Lean kernel | External integer check only | Unknown | Unknown range of $r$ |
|---|---|---:|---:|---:|---|
| 6 | 19–80 | 13 | 49 | 0 | none |
| 7 | 19–278 | 5 | 255 | 0 | none |
| 8 | 19–462871 | 5 | 447322 | 15526 | 129–15654 |
| 9 | 19–6443718 | 5 | 6303923 | 139772 | 129–139900 |
| **Total** | | **28** | **6751549** | **155298** | |

The kernel covers $19\le r\le31$ for $t=6$ and $19\le r\le23$ for $t=7,8,9$. Of these, 16 were already proved in v11. The 12 new proofs use the individual v11 witnesses. The remaining external entries split into 514 individual checks (C11) and 6,751,035 positions covered by two interval certificates (R12). These counts only include the intersection with v10. Compared with v11, 64 new individual checks and extensions of 9,600 and 87,977 positions give **97,641** additional evaluations. No unknown position is filled from the candidate formula.

The [offline reader](out/odd-v12/consulta.html), [interval table](out/odd-v12/intervals.csv) and [manifest](out/odd-v12/catalog.json) use this exact partition. Each bit plane has 863,360 bytes. Read bit `i % 8` in byte `i // 8`, least significant bit first. Read `known.bits` before `positive.bits`. A zero in the first means unknown, represented as null in JSON and an empty CSV value. `kernel.bits` marks unconditional proofs in the table. Indices are zero-based, increasing in $t$ then $r$, with column offsets 0, 62, 322 and 463175. High padding bits are zero.

## Mathematical scope

For $r\ge2$, $t\ge1$ and $d=t(3r-1)$ the assertion is that there exists a real $C$, fixed independently of the finite simple connected $K_{2r+1}$-free graph $G$ of **minimum degree exactly $d$**, such that
$$
\operatorname{diam}(G)\le \frac{3r-1}{r}\frac{|V(G)|}{d}+C.
$$
The following condition is necessary for every admissible input. Its sufficiency remains open here on the ranges specified above.

~~~text
r = 2  or  t ≤ 9  or  (t = 10 and (r ≤ 9 or r = 12))
or (t = 11 and r ≤ 15) or (r ≤ 7 and t ≤ 13) or (r ≤ 6 and t ≤ 14)
or (r ≤ 4 and t ≤ 16) or (r ≤ 3 and t ≤ 21).
~~~

For example, $r=10,11$ give false at $t=10$ and true at $t=11$. The reader uses the established rule outside the v10 domain. It rejects nonmultiples of $3r-1$ in degree mode.

[OddCredit.lean](lean/OddCredit.lean) exposes `E612.Odd.Credit.original`, the equivalence with the rule under `¬waiting r t`, and `asymptotic`, the equivalent formulation for all sufficiently large orders. `with_certificate` has the weaker exclusion `¬unknown r t` **and** a witness premise `waiting r t → Evidence r t`. The [inventory](lean/Odd/CreditInventory.lean) proves both cardinalities and both implications. These cardinality theorems count explicitly defined index sets. They do not certify the external bytes.

The proofs build on the exact five-width criterion `Scalar.width_iff`. The pair inequality used below is necessary for a deficient word. A potential excluding even this relaxation is sufficient for the positive direction. Failure of such a potential cannot establish a graph counterexample.

## Direct kernel check of C11 data

[CreditLoad](lean/Odd/CreditLoad.lean) proposes natural number literals. Its input files in `lean/tools/odd/credit/` have a `C11 r t U K L` header terminated by LF. With $T=3rt$ and $R=d+U$, heights are little-endian 32-bit integers at index $xT+y$ on the torus. Each triangular correction row at index $x(R+1)-x(x-1)/2+y$ contains $U$ bytes in increasing order of $u=1,\ldots,U$.

[Credit](lean/Odd/Credit.lean), [CreditGrid](lean/Odd/CreditGrid.lean) and [CreditSound](lean/Odd/CreditSound.lean) check the coordinates, masks, bounds and all transfers in packed 24-bit lanes using 16-bit heights and 8-bit corrections. Each `CreditR…` module proves its own `Checked` proposition with `decide +kernel`. No correctness assumption on the loader, rotational equality between the three copies, or monotonicity of the proposed corrections is needed. The proof validates the actual packed witness. Byte-for-byte agreement with the regenerated C11 files is a separate reproducibility check.

For consecutive positive widths $x,y,z$ and excesses $u,w$, use $x+y+z=d+w$ and $xw+yu\le2ruw$. The potential in phase $i$ adds $H_i$ and $G_i$, clipping the first coordinate at $R$, the second at $\max(R-x,0)$ and the excess at $U$. The [proof](lean/Odd/CreditProof.lean) establishes

$$
P_i(x,y,u)+Kt \le P_{i+1}(y,z,w)+Kw.
$$

* For $w<U$, positivity gives $y<2rw$. Test every allowed $u$ below $U$ and the capped value $U$ without imposing the pair inequality on the capped value. This covers all larger $u$.
* For $w\ge U$, the check bounds $0\le G_i\le B=(U-t)L$ and tests $H_i(a,q)+B+Kt\le H_{i+1}(q,c)+KU$ on the rim $a+q+c=R$, including zeros. Choose $a=\min(x,\max(R-y,0))$, $q=\min(y,R)$, $c=R-a-q$. Two one-step slopes, $H_i(x,y)\le H_i(x,y+1)+K$ and $H_i(x+1,y)\le H_i(x,y+1)+K$ inside the triangle, control the clamped extensions. The additional cost is at most $K((x-a)+(z-c))\le K(w-U)$.
* Sum all three phases before telescoping around the cyclic word. This handles lengths indivisible by three. The resulting excess inequality excludes deficient mass via `Hex.sum_caps`.

[CreditCases](lean/Odd/CreditCases.lean) turns these checks into unconditional claims for $(31,6),(23,7)$ and $(r,8),(r,9)$ with $19\le r\le23$.

## R12 · A reserve for each row

The v11 translation estimate charges the two ends of a line. A new witness specifies how much additional slack can be used **once** along that line. The height surface, admissibility relation and geometric bounds are unchanged.

Write $\delta=w-t$, $S_l=65536+\operatorname{slope}(P,j,l)$, $C=\operatorname{credit}(w)$ and $M=\operatorname{toll}(w)$. Let $A$ be the previous label at the rotated source, $B_l$ the target label and $E_l\ge0$ an extra reserve indexed by $(j,l,w)$. The local condition is
$$
A-B_l+C+E_l\le\delta S_l.
$$
For $\delta\ne0$ put $D=\lfloor J/|\delta|\rfloor$. For every in-range endpoint $h$ at directed distance zero, one or two from $l$, and **every** intermediate index $v$ including both ends, require
$$
 A-B_h+C+E_v-(M+D E_v)\le\min(\delta S_l,\delta S_h).
$$
These are [Reserve.Valid](lean/Odd/ReserveTest.lean) for all admitted pairs, including boundary cases. The reserve changes the estimate only. It is absent from the graph potential.

In [ReserveLine](lean/Odd/ReserveLine.lean) the translated line has length $n\ge2848J+1$ and displacement $k=2848|\delta|<n$. Take $Y$ to be the least reserve along positions $[k,n)$. In the auxiliary target sequence raise only the first $k$ entries by $Y$. All actual shifted destinations are unchanged. Thus the local estimate pays $C+Y$ everywhere. For each prefix position $i<k$, the minimizer lies between $i$ and $n+i$. Monotonicity of the oriented triangle index and the two-step span bound let us apply the endpoint estimate at that minimizer. Use `Link.coupled_slide` with $C+Y$ and $M+DY$. Since $kD\le n$, the new endpoint charge $kDY$ is absorbed by $nY$. When $k=0$ there is no endpoint cost. [ReserveEdge](lean/Odd/ReserveEdge.lean) and [ReserveClaim](lean/Odd/ReserveClaim.lean) carry the estimate back to the original graph.

| $t$ | $J$ | offset | integer bias quotient | first $r$ | binding bound | leaves | local checks | endpoint and intermediate checks |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| 8 | 48 | 226 | 235 | 15655 | row span | 450562 | 255420654 | 1488603962 |
| 9 | 357 | 1150 | 22 | 139901 | pair $(2,4)$ | 546070 | 251372630 | 1464333124 |

[ReservePlans](lean/Odd/ReservePlans.lean) checks `Safe` and `Link.Funded` in the kernel. `Reserve.from8` and `Reserve.from9` still require the corresponding `Valid` premise. The two compressed arrays in `out/odd-v12/` are checked externally by [verify.cpp](lean/tools/odd/credit/verify.cpp). It reads the packed vertices of the Lean surface, reconstructs reflections and ties, checks coverage and expands all 8,111,104 triangles per surface. It checks decreasing source labels, so the smallest admitted $u$ gives the largest left side for each fixed $w$ and destination. The reserve is independent of $u$. The cap $u=36$ has label zero. Both local and directed tests use integer arithmetic.

After decompression the header is `R12 t J m` followed by LF. Each of $m$ records uses little-endian fields $(j,i,h,s)$ of sizes $(2,2,1,1)$ bytes, 35 unsigned 24-bit labels and 35 unsigned 16-bit reserves. The sparse `reserve8.txt` and `reserve9.txt` list respectively 286 and 312 choices as leaf index, $w$, reserve. [rebuild.cpp](lean/tools/odd/credit/rebuild.cpp) uses them with the earlier `joint8.txt` and `joint9.txt` to recreate labels by integer relaxation. Exploratory optimization of violating cycles helped select the sparse values. Reproduction needs only these values and the deterministic generator. The optimization is outside the proof.

## A limit of this method

[Reserve.barrier](lean/Odd/ReserveBarrier.lean) proves in Lean that the fixed `Joint.T9.cfg`, `Link.base9` and integer bias quotient at most 22 cannot satisfy `Reserve.Valid` for **any** $J\le325$, offset, rank or label and reserve arrays. There is no monotone-label assumption in this obstruction.

Set $X=E(975,74,14)$ and $Z=E(1835,1950,13)$. The three local checks $(j,l,u,w)=(37,3670,14,1),(975,74,13,14),(1835,1950,1,13)$ force $X+Z\le68$. The first local check together with the directed checks from 73 to 74 in row 975 and from 1950 to 1951 in row 1835 gives $64X+80Z\ge5761$. Nonnegativity bounds the same expression by $5440$. The proof evaluates the relevant slopes of the actual surface.

This restricts only the stated R12 family. The $t=9$ row span alone would allow $r=79069$, but the admissibility bound for $(2,4)$ now dominates. Attempts to tighten the underlying admissibility parameters did not yield a verified replacement surface. The obstruction leaves room to change that surface, change the toll, condition on the source excess or use the stronger five-width constraints. No excluded method yields a negative graph result here.

## Reproduction and cost

Use the repository's `lean/` directory, the pinned Lean 4.37.1 toolchain and Mathlib dependencies, Python 3.10+ with LZMA, and a C++17 compiler (default `g++`). The optional offline JavaScript regression uses Node 18+. The build wrapper runs the default `lake build` with one Lean thread and summarizes repeated legacy import warnings. Start from a fresh checkout if changing a binary witness because file reads by an elaborator alone do not invalidate Lake targets.

~~~bash
cd lean
bash tools/odd/build-v12.sh
bash tools/odd/audit-v12.sh
bash tools/odd/replay-v12.sh
python3 tools/odd/credit/reproduce.py --links
python3 tools/odd/credit/reproduce.py --row 128 9
python3 tools/odd/credit/reproduce.py --block 8 127 128
python3 tools/odd/credit/reject.py
python3 tools/odd/credit/query.py --check
python3 tools/odd/credit/query.py 23 --d 612
python3 tools/odd/credit/query.py 128 9
python3 tools/odd/credit/query.py 129 9
python3 tools/odd/credit/query.py 139901 9
node tools/odd/credit/check_ui.mjs
~~~

The last four lookups return kernel, external C11, unknown and external R12 respectively. With `--row R T --emit NEWPATH` the tool also writes a fresh raw certificate. `generate.py` under `tools/odd/credit/` regenerates the 12 Lean data modules from their parameter list. `query.py --write` regenerates the bit planes, interval CSV and metadata from the stated cutoffs. These operations alone establish no new theorem.

* The [default build](out/odd-v12/build.txt) completed 20,135 jobs incrementally with previous dependencies cached. The [replay log](out/odd-v12/replay.txt) combines successful `leanchecker` runs for all 26 new library modules. The [audit](out/odd-v12/audit.txt) includes 31 Lean examples and 56 transitive axiom reports limited to `propext`, `Classical.choice` and `Quot.sound`.
* The audit regenerates the 12 C11 inputs, compares their bytes and historical deterministic fields, rejects 36 damaged inputs and checks both full interval certificates. The [external run](out/odd-v12/external.txt) also regenerates the R12 arrays with matching SHA-256 digests and tests individual endpoints. [Negative controls](out/odd-v12/negative-controls.txt) remove the reserves and corrupt the $w=t$ entries. The JavaScript function was tested under Node against the CSV for every v10 position, with additional exception and degree tests.
* The [individual manifest](out/odd-v12/certificates.csv) retains the 478 v11 rows plus 64 newly generated and checked rows. Recompute all 542 with `python3 tools/odd/credit/reproduce.py --all` or split them with `--block T LOW HIGH`. The full second sweep and a clean rebuild of all historical dependencies were not run. Individual witnesses outside the 12 Lean modules are regenerated on demand. Wall times are measurements, excluded from fingerprint comparisons.

The cloud allocation was four CPUs and 16 GiB RAM. For the new $97\le r\le128$ batches, the summed per-row generation and verification times were 137.91 seconds for $t=8$ (4,084,497,248 transfer checks) and 200.67 seconds for $t=9$ (5,087,330,176). At $r=128$ the raw arrays alone occupy 225,688,176 and 284,947,536 bytes respectively. This method uses $4(3rt)^2+U(R+1)(R+2)/2$ bytes before workspace. Extending the same layout to $(139900,9)$ would require over 278 TB for corrections alone and exceeds the implementation limits. Covering the gap will require a different representation or further uniform arguments.

## Prior work

See [Cambie–Jooken, pp. 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite search. The $r=2$ proof is due to [Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b). [Formal Conjectures PR 7142](https://github.com/google-deepmind/formal-conjectures/pull/7142) discusses an independent build and bridge. No assertion about acceptance of that PR is made here. [Chen–Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) gives prior negative results for $r\ge4$ and $d\ge6(6r-5)(2r-1)(3r-1)$, intersected here with admissible degrees. See [v6](PART-II-V6.md) through [v11](PART-II-V11.md) for the earlier proofs, data, references and scope. No priority claim is intended.
