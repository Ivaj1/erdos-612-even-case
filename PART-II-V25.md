# Erdős 612(ii) · v25 research checkpoint

Based on [v24](PART-II-V24.md), commit `ba6bc111d08475864413acd4e231085784958575`. Part (i), main and all prior proofs are unchanged. This checkpoint has not had independent review. The reported third-party verdict on v3 concerns that earlier submission only.

## Result

For integers $r\ge2$, $t\ge1$ and **exact** minimum degree $d=t(3r-1)$, write $D(r,d)$ for the existence of $C\in\mathbb R$ and $N\in\mathbb N$ such that every finite connected $K_{2r+1}$-free graph on $n\ge N$ vertices with minimum degree equal to $d$ satisfies
$$\operatorname{diam}(G)\le\frac{3r-1}{rd}n+C.$$
The constants can depend on the fixed parameters. The v18 rule says yes if at least one of these conditions holds.

* $r=2$ or $t\le9$
* $t=10$ with $r\le9$ or $r=12$
* $t=11$ with $r\le15$
* $r\le7$ with $t\le13$, $r\le6$ with $t\le14$, $r\le4$ with $t\le16$, or $r\le3$ with $t\le21$

The new theorems [TileBlock199](lean/Odd/TileBlock199.lean) and [TileBlock202](lean/Odd/TileBlock202.lean) prove the six affirmative cases $199\le r\le204$, $t=9$ with all certificate obligations discharged. [TileFinish](lean/Odd/TileFinish.lean) gives the following precise scope.

* `E612.Odd.Tile.six` proves the all-orders bound, hence also the asymptotic one by [eventual_iff](lean/Odd/Eventual.lean).
* `E612.Odd.Tile.through204` proves $D(r,d)\iff t\le9$ throughout $193\le r\le204$.
* `E612.Odd.Tile.original` gives the explicit biconditional in graph language **outside** the following three intervals.
* `E612.Odd.Tile.exact_reduction` proves that the full biconditional is equivalent to the conjunction of these 442 affirmative graph statements. The full explicit Lean classification is still open.

| $t$ | Inclusive $r$ | Count | Evidence still external |
|---:|---:|---:|---|
| 8 | 46–85 | 40 | C11 |
| 9 | 42–192 | 151 | C11 |
| 9 | 205–455 | 251 | 64 blocks, last block also covers 456–458 already proved |

The v10 inventory has **6,906,433 kernel results, 442 exact external results and zero unknowns**. All 6,906,875 answers in that inventory are positive. No external row was promoted on the basis of a solver's exit code. The v23 known/positive planes and the old inventories remain byte-for-byte intact. [catalog.json](out/odd-v25/catalog.json) specifies a six-bit patch to the old kernel plane with its resulting SHA-256. [intervals.csv](out/odd-v25/intervals.csv) and the [offline reader](out/odd-v25/consulta.html) distinguish both levels, including at $r=204,205$. The Python reader also handles arbitrary admissible inputs outside the v10 table.

## From prices to a checked dictionary

The only new binary input per block is a stream of right-to-left differences on the supported part of each price row. The generator uses the v24 integer search with directional rates $(51,12,8)$ in hundredths. The existing stream codec retains its original bias, allowing the same decoder for both blocks. An elaborator proposes a term of type `Stream`. The theorem chain checks the decoded function. The search and unpacker provide candidate data only.

1. [TileRates](lean/Odd/TileRates.lean) checks the three sharper slope inequalities, including the page seams. The original `Good` checks the axes, required support, size bound and original slopes. A stream has an arbitrary value function until all these proofs are supplied.
2. [TileCode](lean/Odd/TileCode.lean) and [TileSound](lean/Odd/TileSound.lean) first cover the directions outside the $36\times36$ square algebraically. Then `Full` checks every index in the square for every $7\le q\le36$. Separate bounded propositions cover half-open index ranges, joined at their exact endpoints. The schedule only affects resource use. The two inequalities on the translated positions are tested in the same lane. The isolated collar, both frontier guards and the last short stripe are covered by `projected` and `transfer`. There are 89 and 90 batch proofs. Each packed window is at most 240 rows, inside two consecutive 256-row pages.
3. For a row $F$ and tilt $c$, [TileKey](lean/Odd/TileKey.lean) gives a leaf the actual increment $F(x+1)-F(x)-c$. A parent uses an ordered pair of child keys. `key_iff` proves exact equality of the adjusted increments is equivalent to sharing a key at a given level. `key_valid` and `query_valid` prove the displacement and both attained extrema. The decomposition takes the largest power of two dividing the **absolute** start and fitting within the remaining increments. Alignment is inherited by both children. The join of pieces of lengths $i,j$ shares one endpoint, so the result covers $i+j+1$ columns, including the last. A zero-length query covers one point.
4. [TileCover](lean/Odd/TileCover.lean) separately aligns the source at $l$ and the destination at $l+w-q$. The constant offset in the destination tilt drops out by `Trace.Valid.reuse`. The legal starting guard excludes truncated shifts. `charge_iff` proves that the initial price difference plus the high destination record minus the low source record is exactly the tilted test. `chooseRun` takes the longest passing prefix among 16 slopes. `run_ok` proves its validity and maximality. A paid initial column guarantees progress even at a singleton. `coverage` reconstructs the natural-number words, proves their quotient and remainder constraints, and inducts at the successor of each final column.
5. Both raw orientations pay by the numeric kernel tests. Hence their antisymmetric average pays at each active column. The proof uses this to certify all the preceding deterministic greedy queries by induction. `Edges.mem` ensures the inclusive row has no holes. The averaged half-plan retains $w\le p$ and for $w=p$ cuts the row at $\min(z,h)$. `HalfPlan.block` reflects the other half, applies `leaders_iff`, and `Block.claim` reaches the original graph statement.

This is a different evaluation strategy from loading an intern table. The kernel proves the validity of the canonical aligned reconstruction on the actual stream. It does **not** evaluate the C++ hash table or certify its serialization or reported number of entries. The numeric work uses both orientations and includes padding. The tenfold reduction in sampled dictionary nodes in v24 refers only to node counts. The measurements below quantify actual kernel costs. There is no separate cuts file, transpose or matrix of references.

## Necessary conditions on small-rank prices

For a reference rank $H$, a letter consists of width $Ht+X$ and a positive excess. At rank $r$ its width is $rt+X$. For a family of exact six-layer prices $P_r$ let
$$F_r(a,b)=P_r(a,b)-P_r(b,a).$$
Both directions of a realizable three-letter transition imply $F_r(a,b)-F_r(b,c)\le 2Y$, where $Y$ is the centred middle width. [TileSector](lean/Odd/TileSector.lean) sums these inequalities. If a path of centred mass $-1$ starts and ends at pairs of equal letters, the sum of the drops $F_s-F_r$ at changes from rank $s$ to $r$ must be at least 2. The switches here decrease the rank by one or two. Each individual window passes `Port.valid`, hence `Port.realize` applies. Varying ranks prevent interpreting such a walk as a counterexample at any fixed rank.

[TileProbes](lean/Odd/TileProbes.lean) reuses the two v24 centred walks and moves the switches to three different phases. For eight, all six switches are between ranks 46 and 55. For nine, all eight are between 42 and 50. The following sets use ordered pairs. A large drop is required in **each** row, at possibly different switches.

| Zone | First excess | Second excess | First centred width | Second centred width |
|---:|---:|---:|---:|---:|
| 0 | 13–15 | 1 | 550 to 700 | −450 to −350 |
| 1 | 1 | 5–12 | −450 to −350 | −325 to −125 |
| 2 | 5–12 | 13–15 | −325 to −125 | 550 to 700 |

`Sector.three8` and `Sector.three9` require some variation $F_s-F_r\ge1/3$ and $\ge1/4$, respectively, in each zone. In particular, changing only cuts adjacent to a unit excess cannot work. Zone 0 additionally lies in $Y<-X-Y<X$. In the same sector consider $X=1,Y=-1$ with both excesses $t+1$. Denote this central flux by $M_r$. Two low-rank transitions and one high-rank transition bound $M_J-M_L\le1$. Consequently in zone 0 the drop must exceed the central drop by at least $1/6$ for eight and $1/8$ for nine at some switch. Even an arbitrary nonlinear additive shift shared by the antisymmetric price throughout this open sector fails. No symmetry of the base price is assumed.

### A width-dependent slope

An oriented cut has $(Y-X)(2X+Y)(2Y+X)\ge0$. Put
$$g(X,Y)=\min(|Y-X|,|2X+Y|,|2Y+X|).$$
The model [Follows](lean/Odd/TileTaper.lean) only asks on this orientation for
$$F_r(a,b)=F_{53}(a,b)+(r-53)f(g(X,Y)).$$
The base can depend on both full letters. This models a slope attenuated near any of the three medians, with arbitrary dependence on the least gap. The path search uses one predecessor per state and is heuristic. The [samples](lean/Odd/TileSamples.lean) are checked afresh without that restriction.

For $t=8$ with $f(i)=ci$, two tests force $1646c\le10$ and $-468c\le-4$, an impossibility. For $t=9$, take $f(0)=0$ and $0\le f(j)-f(i)\le (j-i)f(1)$ whenever $i\le j$. At rank $r$, a step from gap $i$ to gap $j$ costs at least
$$\min(0,(r-53)(i-j))f(1)$$
in the rank correction. Summing 131 verified steps of centred mass $-7$ gives $-2049 f(1)\le -14$. The central probe at 42 and 192 instead gives $150 f(1)\le1$. This rules out the entire class, including every $f(i)=u\min(i,c)$ with nonnegative **real** $u,c$. [TileRays](lean/Odd/TileRays.lean) gives `no_linear8`, `no_taper9` and `no_clip9`. Eight's result only excludes the linear shape. These results concern shared models for whole rank intervals. They leave open slopes using another coordinate, dependence on both excesses, and price systems specific to a subinterval.

### A finite test of a two-coordinate correction

The next candidate uses the radius $\rho=\max(|X|,|Y|,|X+Y|)$ and the sign $s$ of $(Y-X)(2X+Y)(2Y+X)$. Write $\phi=s g\rho$. For each interval separately, look for one base $A$ such that
$$P_r(a,b)=A(a,b)-\frac{\phi(X,Y)}{40r}.$$
[radial.py](lean/tools/odd/tile/radial.py) takes the triples from the five paths above and includes $(a,a,b),(a,b,a)$ with $a=(x,t+m)$, $b=(m-2x,t+m)$ in centred coordinates, $1\le m\le8$ and $1\le x\le\lfloor tH/2\rfloor+1$. It tests all possible ranks for each triple using the integer six-layer predicate, including both directions when forming the inequalities. At a fixed contact the tightest bound on $A(a,b)-A(b,c)$ occurs at one of the two extreme **active** ranks, even if some intermediate ranks are inactive. The constraint is affine in $1/r$. The solver uses integer weights scaled by $40\operatorname{lcm}(L,\ldots,H)$ and then checks the resulting base at both extremes.

This **external sample test** passed for 5,313 active forward triples for eight and 12,558 for nine, with 155,017 and 1,134,928 active forward rank incidences respectively. A contact outside that sample could invalidate the ansatz. Other contacts remain untested and the evidence levels are unchanged. A useful next step is to search for negative cycles after adding all successors of each cut on the five paths. Only if this survives should one attempt a general proof of the extreme-rank bounds and of coverage for every contact.

## Reproduce

Apply the patch to the exact v24 base or use the v25 checkout. For a source archive start with the full v23 tree, overlay v24 and then v25. Use the pinned Lean 4.37.1 and Mathlib lock, Bash, Python 3.10+ with assertions enabled and a C++17 compiler. No numerical optimizer is required. From a clean checkout run

~~~sh
cd lean
lake exe cache get
bash tools/odd/build-v25.sh --prepare
bash tools/odd/audit-v25.sh
bash tools/odd/replay-v25.sh
~~~

The explicit classification target is `LEAN_NUM_THREADS=1 lake build Odd.TileFinish`. The last obstruction target is `LEAN_NUM_THREADS=1 lake build Odd.TileRays`. Plain `lake build` omits them. The build script checks input digests before building. The no-option invocation is for an already prepared tree. Preparation regenerates older groups by the v23 procedure and the two new streams, checks the generated schedules and runs the new branches in series. The [manifest](lean/tools/odd/tile/binary-inputs.csv) lists paths from the repository root, lengths, SHA-256 values, consumers and whether tracked or generated. All 70 direct inputs (1,259,738,274 bytes) are accounted for, plus two tracked upstream reserve inputs. The optional [v23 extraction manifest](lean/tools/odd/gully/extraction.json) still applies to all historical data. The two additions are deterministic and require no release asset.

| Direct input under lean/ | Bytes | SHA-256 |
|---|---:|---|
| `.lake/tile/199-201.bin` | 3,917,192 | `0f6787251e2618d235644886c4f449cfcfa7b44329391df164a7ab01a0153a93` |
| `.lake/tile/202-204.bin` | 8,064,944 | `3044ec940260244e82f10209d732a0dc42c5e7ffc038d97b593b9f6b6b8703f2` |

**Lake does not track a changed binary read during elaboration.** Restore modified tracked inputs, move stale generated groups aside, then run `bash tools/odd/build-v25.sh --fresh` and both audits. This regenerates and verifies the data and clears this project's build results before recompilation. It keeps dependency caches. Do not refresh reference hashes to work around an input mismatch. The replay script also accepts a single stage, one of `199`, `202`, `finish`, `rays`.

To repeat the cheap independent checks after preparation, run from lean/

~~~sh
python3 tools/odd/tile/prepare.py 199 202
python3 tools/odd/tile/groups.py 199 202
python3 tools/odd/tile/inputs.py
python3 tools/odd/tile/census.py
python3 tools/odd/tile/rays.py
python3 tools/odd/tile/radial.py
python3 tools/odd/tile/query.py --check
python3 tools/odd/tile/query.py 204 --d 5499
python3 tools/odd/tile/query.py 205 9
node tools/odd/tile/check_ui.mjs
~~~

Node 18+ is needed only for the last optional offline reader test. The search in `rays.py` regenerates the entire sample module and compares it with Git. Neither this search nor the scheduling census enters the Lean theorem as an assumption.

## What ran and how much it cost

The cloud cgroup provided four CPU equivalents and 16 GiB of RAM. The [build log](out/odd-v25/build.txt) reports successful incremental commands with one worker, including Lake startup and excluding development retries. Measurements use wall time and the largest child RSS in KiB. The memory figures exclude concurrent processes. The first row charges all new common block infrastructure to the first interval. Disk figures count apparent bytes in the two inputs and corresponding Lean outputs including temporary setup descriptions. The last column is a subset.

| $r$ | Build seconds | Build peak KiB | Replay seconds | Replay peak KiB | Bytes on disk | Of which .olean |
|---|---:|---:|---:|---:|---:|---:|
| 199–201 | 357.492 | 7,905,192 | 282.866 | 6,700,468 | 81,781,643 | 16,455,392 |
| 202–204 | 302.628 | 8,158,352 | 227.108 | 6,963,624 | 47,934,417 | 12,812,272 |

The final incremental invocation of the two targets ran in 64.713 seconds with the classification target already built. The [audit](out/odd-v25/audit.txt) took 25.107 seconds. Its 68 transitive reports use only the standard set of propext, Classical.choice and Quot.sound. Nine kernel examples include the block boundaries, non-monotone exceptions, the first external ranks and a multi-piece aligned query. [Replay](out/odd-v25/replay.txt) covers all 19 new library modules. The 202 wrapper was edited during its first execution and failed after the checker exited. The recorded successful retry uses the finished script. [Regeneration and regressions](out/odd-v25/profile.txt) cover the two byte streams, all inputs, generated Lean schedules and probes, and the JS reader on every table position. Regenerating both streams together took 3.583 seconds. This run reused previously built dependencies and historical proofs. A clean-room rebuild of the historical tree and a second independent mathematical review remain untested.

## Concrete continuation

* The first unprocessed block is 205–207. [Bounds.high](lean/Odd/SlabRange.lean) currently imposes $b\le205$. Raising that limit requires new proofs of arithmetic bounds, even before changing any files with data. Implement a separate parameterized board so the earlier proofs continue to use the original one. First certify 205–207 with its existing rates. Then test 208–210, which uses $(85,43,23)$ and reaches excess 94 in the proposed schedule. It requires either a wider search square or improved rates. The next block uses $(53,15,12)$.
* For $b\ge293$, the width $14b$ exceeds 4,096. Use at least 13 coordinate bits to reach 6,412 and reprove every carry, mask and page seam. Try 26-bit or wider lanes with stripes of 96–128 rows to offset the growing width. This layout is a proposal. Coverage and guard arithmetic must be proved before any interval is counted.
* The [integer census](out/odd-v25/stripes.csv) counts 1,163,588,412 padded lanes for the two proved blocks. Its projection for the remaining 64 is 99,139,598,124 lanes over 131,342 stripes and 1,329,120,772 input bytes. The largest single projected stream has 40,791,320 bytes. At the measured ratio of seconds to lanes, extrapolating 227.708 + 302.628 build seconds and 282.866 + 227.108 replay seconds gives about 12.6 and 12.1 hours respectively. This excludes the initial shared build and makes no allowance for larger arithmetic, new proofs, generation, or final linking. No remaining block is certified by this estimate.
* The overlay had under 170 MB available after testing. Compressing and byte-checking the 19 regenerable Lake setup descriptions brought that to about 276 MiB. Provision another 6–10 GB of working space for those blocks, including the inputs, compiled terms and temporary Lake files. Prefer 24–32 GiB of RAM until the wider layout has been profiled. Generate one stream per interval, run its tests serially, retain its proof imports, and keep separate replay logs before assembling the root module. This budget excludes a clean dependency installation.
* The C11 investigation has a different bottleneck. The v24 direct forecast of about 166 build hours and 98 replay hours still rests on two small timings. 118 cases exceed that encoding's width. The new obstructions narrow the search for a shared price. The two-coordinate correction above is a cheap next falsification test. None of the 191 C11 cases is upgraded by it.
