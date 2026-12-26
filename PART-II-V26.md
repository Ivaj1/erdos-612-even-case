# Erdős 612(ii) · v26 checkpoint

The base is [v25](PART-II-V25.md), commit `ee766d7c495377fbf747dc6999ac8647e8fa2ce7`. This update adds files only. It leaves main, part (i) and earlier checkpoints in place.

## Scope of the result

For integers $r\ge2$, $t\ge1$ and $d=t(3r-1)$, let $D(r,d)$ mean that there exist a real $C$ and an integer $N\ge0$ such that every finite connected $K_{2r+1}$-free graph of order $n\ge N$ and minimum degree **equal to** $d$ satisfies
$$\operatorname{diam}(G)\le\frac{3r-1}{rd}n+C.$$
The constants may depend on the fixed parameters. The explicit rule from v18 is the disjunction of

* $r=2$ or $t\le9$
* $t=10$ with $r\le9$ or $r=12$
* $t=11$ with $r\le15$
* $r\le7$ with $t\le13$, $r\le6$ with $t\le14$, $r\le4$ with $t\le16$, or $r\le3$ with $t\le21$.

[WideFinish](lean/Odd/WideFinish.lean) proves the following statements.

* `E612.Odd.Wide.three` proves the all-orders bound for $t=9$ and $205\le r\le207$, including $d=5526,5553,5580$. The [block proof](lean/Odd/WideBlock205.lean) uses no assumptions about a certificate.
* `E612.Odd.Wide.through207` gives $D(r,d)\iff t\le9$ for all $193\le r\le207$.
* `E612.Odd.Wide.original` proves the graph biconditional for **every admissible pair outside the three intervals below**. This uses the existing [asymptotic equivalence](lean/Odd/Eventual.lean).
* `E612.Odd.Wide.exact_reduction` proves that the unrestricted explicit classification is equivalent to the conjunction of the 439 affirmative graph statements in the table. That conjunction is still pending in Lean.

| $t$ | Inclusive $r$ | Count | Strongest available evidence for those cases |
|---:|---:|---:|---|
| 8 | 46–85 | 40 | Exact external C11 certificates |
| 9 | 42–192 | 151 | Exact external C11 certificates |
| 9 | 208–455 | 248 | Exact external prices in 63 blocks, the last also covers 456–458 |

All 6,906,875 positions of the v10 inventory have affirmative answers by the recorded evidence. **6,906,436** have kernel proofs, **439** rely on external integer certificates and **zero** are unevaluated. Three positions moved into the first group in v26. The [catalog](out/odd-v26/catalog.json) reuses v23's immutable known and positive planes and specifies an XOR correction of nine bits to the v23 kernel plane, including the six from v25. The [CSV](out/odd-v26/intervals.csv) and [standalone reader](out/odd-v26/consulta.html) show the source of each result. The reader's calculation and the static summary and chart are tested against the CSV.

## Why the two width statistics do not give one common price

Write a letter as $a=(a_1,p)$, with translated width $a_1$ at reference rank $H$ and excess $p$. Put $X=a_1-Ht$ and $Y=b_1-Ht$. The [exact contact](lean/Odd/PortPrice.lean) at $r$ uses actual widths $X+rt,Y+rt,Z+rt$, and the three specified excesses. It must occur in the period-six construction. A price pays for a contact if $P_r(a,b)-P_r(b,c)\le Y$.

For $u=Y-X$, $v=2X+Y$, $w=X+2Y$ define the signed product of gap and radius
$$\phi(a,b)=\operatorname{sgn}(uvw)\min(|u|,|v|,|w|)\max(|X|,|Y|,|X+Y|).$$
All three medians have value zero. The v25 sample tested $P_r=A-\phi/(40r)$. The [endpoint theorem](lean/Odd/RadialLocal.lean) `Radial.ends_iff` proves the exact endpoint rule for $A+g(r)\phi$ whenever $g$ is nondecreasing on positive ranks. The difference for each **fixed triple** is monotone in one direction according to the sign of $\phi(a,b)-\phi(b,c)$. Use the first and last ranks at which that triple is **actually active**. A gap in this set is harmless. A test on only some triples can miss a violation.

Here is a stronger obstruction. Denote the antisymmetric difference of any price by $F_r(a,b)=P_r(a,b)-P_r(b,a)$ and put $\psi(a,b)=\phi(a,b)-\phi(b,a)$. Allow every possible real function $g$ on the ranks, an arbitrary common base $A$ on pairs of **full letters**, and an unrestricted symmetric part. Require only
$$ F_r(a,b)=A(a,b)-A(b,a)+g(r)\psi(a,b).$$
[RadialLedger](lean/Odd/RadialLedger.lean) defines this condition as `Fits`. The [eight](lean/Odd/Radial8.lean) and [nine](lean/Odd/Radial9.lean) proofs `no_flux8` and `no_flux9` exclude it throughout their respective C11 intervals. For nine, `no_flux56` rechecks the shorter interval $42\le r\le56$ after shifting the reference to 56. The base can be chosen afresh there. The conclusions apply to the proposed reciprocal correction by `no_trial8` and `no_trial9`.

### Checkable contradiction

1. [Port.check](lean/Odd/PortWalk.lean) gives both orientations of each active contact. Adding the two price inequalities yields $F_r(a,b)-F_r(b,c)\le 2Y$.
2. Each path starts and ends at a cut with two equal letters. Its ranks can change at each step. Summing cancels the base entirely. Let $C_{rj}$ be the sum of $\psi(a,b)-\psi(b,c)$ at rank $r$ on path $j$, and $M_j$ the sum of centred middle widths on that path. The path requires $\sum_r C_{rj}g(r)\le 2M_j$.
3. The data give positive integer weights $w_j$ with $Cw=0$ row by row, yet $\sum_jw_jM_j<0$. This implies $0<0$. The kernel checks every path, diagonal boundary, rank, frame, balance and cost. Mixed-rank paths are valid tests of the proposed price family. They do not exhibit a deficient graph at any fixed rank.

| $t$ | Paths | Steps | Ranks used | Distinct forward triples | Absent from the v25 sample in both orientations |
|---:|---:|---:|---|---:|---:|
| 8 | 40 | 7,151 | 46–85 | 5,686 | 5,617 |
| 9 | 15 | 2,028 | 42–56 | 949 | 947 |

For discovery, a path search retaining one predecessor per state alternated with a numerical separation LP. For each fixed letter sequence the least slack is obtained by choosing a worst active rank at each step. Keep the resulting path inequalities, solve for the best minimum slack, then search for another violated path. A negative objective suggested a small set of rows. The proof only needs the embedded paths and the integer relation. [walks.py](lean/tools/odd/wide/walks.py) decodes the steps directly from the Lean literals, tests both orientations by a separate integer six-width computation and reconstructs the primitive weights by rational elimination on the path coefficients. The last weight is normalized to one before clearing denominators. Neither a numerical solver nor a claim of exhaustive path search enters the proof.

## How to cover regions exactly

The obstruction permits the underlying base to change with the active labels. [RadialRegions](lean/Odd/RadialRegions.lean) gives an exact test for that next step.

1. Assign a label $i$ to each $(r,a,b)$, allowing dependence on excesses and the rank, and a plane $c_i+k_i r+u_i a_1+v_i b_1$ to each label. Add $g(r)\phi(a,b)$. For a fixed triple set $\delta=\phi(a,b)-\phi(b,c)$.
2. Split its actual active ranks by the **pair** of labels $i,j$ at $(a,b),(b,c)$. On every nonempty set of ranks so obtained, use a maximizer of $(k_i-k_j)r+\delta g(r)$. This is all the rank dependence in the residual. `attain` and `transfer` justify the step including ties and disconnected subsets.
3. At a fixed pair of labels, maximizing rank and sign of $\delta$, project each qualifying triple to $(a_1,b_1,c_1,|\delta|)$. Include zero on the nonnegative side. The inequality is affine on this projection, with constant $c_i-c_j+Ht+(k_i-k_j)r$ and coefficients $(u_i,v_i-u_j-1,-v_j,\pm g(r))$. The last sign is the sign selected above. Labels are evaluated at the actual points, including seams. The different excesses are still used in the fibre test.
4. `finite_face` bounds the projection by an explicit finite image. [Jump.support](lean/Odd/JumpHull.lean) maximizes an affine form there and breaks ties with a second form. It suffices to check the exposed corners of the actual projected set. `regions_iff` proves equivalence with all price inequalities, including the converse.

`Radial.regions_all` gives an existence equivalence with $D(r,d)$ throughout the interval. Its completeness direction allows one label per input, so a small number of regions is a separate objective. `E612.Odd.Wide.regional_reduction` applies this equivalence to the 191 small cases, leaving the other 248 statements unchanged. `requires_variation8` and `requires_variation9` show why a constant base fails. No compressed set of regions covering either whole C11 interval has been found. A concrete next test is to split the base by rank and excess labels, use the two exact lists of paths as necessary inequalities on the planes, and separate further violated paths before attempting a proof of coverage of the maximizing fibres. Any proposed list of corners requires a proof that it controls all those projected contacts.

## Removing the old arithmetic cutoff

[WideWords](lean/Odd/WideWords.lean), [WideCode](lean/Odd/WideCode.lean), [WideGeometry](lean/Odd/WideGeometry.lean) and [WideSound](lean/Odd/WideSound.lean) provide a second implementation in `E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide`. This keeps earlier proofs intact. For $193\le a\le b$, the physical condition is $14b<2^{13}$, allowing $b\le585$. In particular `remaining` proves the bounds for all residual block endpoints through 458. There is still a finite field width.

The packed integers have 27 bits per lane, including a comparison flag, 13-bit coordinates and a 20-bit price field centred at 524288. The proofs bound comparisons and guard arithmetic even for lanes that will be masked out. Pages have 128 rows. Each stripe has height at most 120 and is covered by adjacent pages. The support, increments, seams, sign tests, isolated collar, two frontier inequalities and last partial stripe enter the proof. The uniform bounds concern the checker. They cannot establish any price table by themselves.

* `block` takes `Good` and `Complete` for the $109\times109$ schedule using the original rates $(85,43,23)$ in hundredths. It uses `leaders_iff`.
* `plan` takes `Good`, `Sharp` and `Full` for the $36\times36$ schedule with $(51,12,8)$. The older algebraic rate lemmas handle positions outside the tighter square. All $7\le q\le36$ and indices $0\le n<1296$ are covered by the generated [first](lean/Odd/WideRun2050.lean), [second](lean/Odd/WideRun2051.lean) and [third](lean/Odd/WideRun2052.lean) stages for 205–207. There are 91 checks joined at matching half-open boundaries. The stream has 4,149,424 supported positions. The schedule counts 2,383 stripes, 209,832 rows and 608,093,136 padded lanes. The kernel checks the decoded function itself, independently of the search and scheduling code.

## Reproduction

Apply the patch to v25, or overlay the v24, v25 and v26 changed files in that order on the full v23 tree. Use the pinned Lean 4.37.1 and Mathlib lock, Bash, Python 3.10+ with assertions enabled, and a C++17 compiler. A prepared v25 build can resume with `bash tools/odd/build-v26.sh --resume` from `lean/`. To start from a clean source tree, use

~~~sh
cd lean
lake exe cache get
bash tools/odd/build-v26.sh --prepare
bash tools/odd/audit-v26.sh
bash tools/odd/replay-v26.sh
~~~

The exact target is `LEAN_NUM_THREADS=1 lake build Odd.WideFinish`. Plain `lake build` omits it. On a fully prepared tree `bash tools/odd/build-v26.sh` checks inputs and schedules before building the target. The replay stages can be run separately with arguments `205`, `radial` and `finish`. The [audit](lean/OddWideTests.lean) includes graph degrees, excluded ranks, nonmonotone exceptions and the 585/586 width boundary. Additional checks from `lean/` are

~~~sh
python3 tools/odd/wide/walks.py
python3 tools/odd/wide/space.py
python3 tools/odd/wide/query.py --check
python3 tools/odd/wide/query.py 207 --d 5580
python3 tools/odd/wide/query.py 208 9
node tools/odd/wide/check_ui.mjs
~~~

Node 18+ is only for the last offline reader regression. The [manifest](lean/tools/odd/wide/binary-inputs.csv) lists paths relative to the checkout root, sizes, SHA-256, consumers and regeneration status for all 71 direct inputs (1,268,042,916 bytes) and two tracked upstream reserves. The entries inherited from v25 are identical. See the [v23 extraction manifest](lean/tools/odd/gully/extraction.json) for older release groups. The only new binary is `lean/.lake/wide/205-207.bin`, 8,304,642 bytes, SHA-256 `6d2a1c55395adade05b2a9658eecd2876670b246304bd181c20735b28b97bbfd`. [prepare.py](lean/tools/odd/wide/prepare.py) regenerates it from tracked sources. The two lists of paths are embedded in the Lean sources. No new binary release asset is needed.

**Lake does not track changes to files read by the elaborator.** If a binary has changed, restore tracked sources, move stale generated files aside, run `bash tools/odd/build-v26.sh --fresh`, then both audits above. This mode validates the inputs and clears project build products with `lake clean erdos612full` before rebuilding. Preserve dependency caches. Treat a checksum mismatch as an error. Never update the expected digest to pass the test.

## Measured costs and a bounded continuation

This was an incremental build on a four-core quota and 16 GiB memory limit. Lean and replay stages were run in series. [Build excerpts](out/odd-v26/build.txt), [axiom reports](out/odd-v26/audit.txt), [leanchecker](out/odd-v26/replay.txt) and a [profile](out/odd-v26/profile.txt) record the successful runs. Earlier code and Mathlib were reused. A clean reconstruction of the historical build was not repeated.

| Operation | Wall seconds | Peak RSS, KiB |
|---|---:|---:|
| Generate 205–207 | 3.418 | 83,852 |
| Regenerate and compare bytes | 2.728 | 83,920 |
| WideCode and three data stages, WideWords already built | 216.955 | 7,369,100 |
| WideGeometry, WideSound and WideBlock205 | 63.436 | 8,350,588 |
| Replay eight block modules | 233.760 | 7,154,328 |
| RadialLedger and Radial9 | 59.748 | 5,613,540 |
| Radial8 | 106.147 | 9,067,164 |
| RadialRegions | 24.415 | 4,560,028 |
| RadialLocal and WideFinish | 41.303 | 5,774,544 |
| Replay four radial modules | 136.513 | 8,185,448 |
| Replay RadialLocal and WideFinish | 38.122 | 4,645,716 |
| Audit | 25.302 | 5,282,568 |
| Final checked build on prepared tree | 33.395 | 919,776 |

All 14 new library modules passed replay. All 64 transitive axiom reports are contained in `propext`, `Classical.choice` and `Quot.sound`. Ten kernel examples passed. Imported historical modules still emit repeated diagnostics. There are no unfinished proofs or additional axioms in these files. The UI check ran under Node with a simulated document, including all 6,906,875 lookups. It did not test browser rendering.

* The eight block modules used 69,423,798 bytes in the build tree, of which 21,440,240 were `.olean` files and 47,404,961 were transient Lake descriptions. Including the new stream gives 77,728,440 bytes. With all 14 modules built, the 14 `.lake/build/ir/Odd/<module>.setup.json` descriptions were archived and verified byte by byte before their temporary copies were removed. This reduced 87,753,912 bytes to 3,878,396 and left 249,884,672 bytes available. They can be regenerated on recompilation. Preserve the built modules, their hashes and traces for incremental work and replay. Keep all tracked witnesses, exports, Git history and input manifests. The compiler used to generate the stream lives in a temporary directory. No dense tables were saved.
* [space.py](lean/tools/odd/wide/space.py) reads the v25 census and estimates 1,320,816,130 input bytes over the 63 remaining blocks, at most 40,791,320 for a single stream. It projects 221,710 stripes and 99,678,576,018 padded lanes with the v26 stripe height, including the general schedule for 208–210 and 211–213. These are scheduling estimates only. The old timing forecast cannot certify feasibility.
* The next block is 208–210. Extend the generator beyond 205, use the original rates $(85,43,23)$, emit the `Pass` proofs for $7\le q\le36$ over $[0,11881)$, and link by `append` to obtain `Complete`. Its input is projected at 8,547,848 bytes and 7,725 stripes. Start with a short range and remeasure. For 211–213 the older candidate had rates $(53,15,12)$, so use the general schedule unless a new rate theorem is supplied. The other 61 can first be attempted at the sharper rates. Each still needs all checks. Only the 205–207 schedule and data are implemented here.
* Generate and check a single stream at a time. After a successful build and replay, a generated stream may be archived or regenerated later from the same pinned sources. Restore it and verify its hash before a whole-tree audit. For the entire remaining block sequence, plan for 6–10 GiB of **additional** free working space above an existing build, one compiler at a time and preferably 24–32 GiB RAM. This is a planning allowance for hashed inputs, growing compiled data and staging. Only the table above is measured. No day-long verification was launched. The 191 C11 cases separately require a more flexible family of prices or their individual certificate proofs.

## Related work and review status for future release notes

Retain the earlier credits to Kitamura, Chen–Chen, Cambie–Jooken and the other cited authors in the preceding reports. The submission [UDG4PB by ToskElCalcetin](https://erdosproblemaday.com/submission/udg4pb) cites Ivaj's twelve pairs in part (i) and proves a uniform bound under a minimum-degree lower bound $\delta$. The classification here fixes the minimum degree exactly and asks for an equivalence at each admissible pair. According to the status supplied by Ivaj, [32W5A4](https://erdosproblemaday.com/submission/32w5a4) for part (i) and [RT6FPU](https://erdosproblemaday.com/submission/rt6fpu) for part (ii) v3 are VERIFIED. These pages could not be independently retrieved in this session. Neither review covers v26. This is a research checkpoint.
