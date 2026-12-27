# Erdős 612(ii) · v28 proof update

**The kernel now covers every admissible pair with $t\ne9$, in particular the entire multiplier-eight family.** Relative to [v27](PART-II-V27.md), 106 additional true pairs have Lean proofs. The explicit table is unchanged. The full explicit biconditional still needs 333 positive cases, all at $t=9$.

This is an additive change to private snapshot `9c39f1ce3deb9873f789c3a29e087860561bdb81`. The 1,851 Lean source files match the [public v27 commit](https://github.com/Ivaj1/erdos-612-even-case/commit/a4310f4e8b5a209ae6aafdbbe091818156447e54) by Git blob and mode. The public tree has additional release material and changes in historical reports, tables and four Python programs. The patch leaves all those files and part (i) untouched.

## Statement and evidence

Fix $r\ge2$, $t\ge1$ and $d=t(3r-1)$. Write $D(r,d)$ for the assertion that there exist $C\in\mathbb R$ and $N\in\mathbb N$ such that every finite connected $K_{2r+1}$-free simple graph with $n\ge N$ vertices and **minimum degree equal to $d$** satisfies
$$
\operatorname{diam}(G)\le\frac{3r-1}{rd}\,n+C.
$$
The coefficient is $(3r-1)/r$ times $n/d$ in the bound. The two existential quantifiers precede the graph quantifiers. [FrostFinish](lean/Odd/FrostFinish.lean) and [FanFinish](lean/Odd/FanFinish.lean) spell out the asymptotic statement, using `eventual_iff` to pass between the two forms.

The v18 rule is the disjunction
$$
r=2\ \lor\ t\le9\ \lor\
(t=10\land(r\le9\lor r=12))\ \lor\
(t=11\land r\le15)\ \lor\
(r\le7\land t\le13)\ \lor\
(r\le6\land t\le14)\ \lor\
(r\le4\land t\le16)\ \lor\
(r\le3\land t\le21).
$$
At $r=10,11$, the entries for $t=10,11$ are respectively false and true. No monotonicity assumption is used.

The following names are in `E612.Odd.Fan`.

| Theorem | Conclusion |
|---|---|
| `original_eight` | $D(r,8(3r-1))$ for all $r\ge2$ |
| `outside_nine` | Equivalence with the rule for all $t\ne9$ |
| `original` | Equivalence with the displayed rule outside `remaining`, with the full graph quantifiers |
| `bands` | For $81\le r\le116$ or $193\le r\le237$, $D(r,d)$ iff $t\le9$ |
| `exact_reduction` | The global biconditional holds iff the three remaining positive assertions hold throughout their respective intervals |
| `inventory` and `bounded` | Finite counts of added positions and remaining positions, with an exhaustive bound |

| Multiplier | Newly checked ranks | Number | External ranks still needed |
|---|---|---:|---|
| 8 | 46–85 | 40 | None |
| 9 | 81–116 | 36 | 42–80 and 117–192 |
| 9 | 208–237 | 30 | 238–455 |

The three outstanding ranges contain 39, 76 and 218 ranks. The 6,906,875 positions of the historical v10 inventory now split into 6,906,542 kernel cases, 333 positive entries with exact external certificates and zero unknown values. This is a count on the finite inventory. The graph theorems also cover the infinite tails outside that inventory. The [intervals](out/odd-v28/intervals.csv) and [catalog](out/odd-v28/catalog.json) give a compact update to the v23 bit planes. Only the evidence plane changes.

## Proof details

At $t=8$, [FrostCycle](lean/Odd/FrostCycle.lean) restricts the local transfer requirement to cuts with strictly positive widths, proved from the word. It retains the existing endpoint argument. The [board](lean/Odd/FrostBoard.lean) uses the triangular support $x,L\ge1$, $x+L+5\le12b$ for a rank interval $[a,b]$. Its price satisfies $8|G(x,L)|\le\max(0,12a-20-x-L)$. The [range proof](lean/Odd/FrostRange.lean) justifies the screen on directions, the lower and upper bounds on all row indices and the additional floor $p+q+w\ge25$ for $q\le12$ when $b\le a+2$. [FrostSound](lean/Odd/FrostSound.lean) checks both translated windows, including page boundaries. The 16 streams use 4,895,084 bytes. This replaces 40 separate C11 runs.

At $t=9$, [RimeEnd](lean/Odd/RimeEnd.lean) gives a new endpoint estimate valid for $r\ge81$. Put $m=\max(p,q)$. When $m\ge32$, keep the square for the larger excess, use the tangent at $3r/5$, and bound the depth term below by $-\max(r^2,2rm)$ by splitting on its sign. The corresponding width is at most $14r+m-10$. When $m<32$, the sign argument handles the central term and a tangent at $r/3$ suffices. The proof retains the three cut inequalities and the original reserve with offset 17. [RimeCycle](lean/Odd/RimeCycle.lean) telescopes this estimate on words.

For both new checks, writing $c=3t$, $k=a$ when $2q\le c$ and $k=b$ otherwise, let
$$
D=2kq+t+x+z-ck-q.
$$
On each live transition $D>0$, $qx\le Dp$ and $qz\le Dw$. Adding gives $q(x+z)\le(p+w)D$, a bound on $D$ if $p+w<q$, and the necessary inequality at the maximum permitted sum on the lower side. See [RimeRange](lean/Odd/RimeRange.lean) and [RimeSound](lean/Odd/RimeSound.lean). Integer screens and complete intervals of rows handle all remaining directions. The slopes in hundredths are $(51,12,8)$ except at ranks 85, 89 and 116, where [RimeExtra](lean/Odd/RimeExtra.lean) uses $(51,43,23)$ and covers the extra directions. These 36 streams use 34,047,288 bytes.

Above 207, [Fan](lean/tools/odd/fan/prepare.py) splits 208–213 into three pairs of ranks so that the same sharp slopes work for every block. Eleven interval certificates cover 30 ranks in 105,550,190 bytes. The old [WideSound](lean/Odd/WideSound.lean) argument applies. Each proof reaches `Claim`. All three generators supply data to `wideInput%`. The kernel checks the decoded prices through the packed inequalities, page and direction proofs. Search, binary decoding and checksums are outside the logical assumptions.

### A limitation of the strip certificate

[Barrier](lean/Odd/RimeBarrier.lean) removes the minimum-rank field and asks for a function satisfying the two strip conditions alone, namely the reserve and the transfer for every live `Strip.Run`. [RimePaths](lean/Odd/RimePaths.lean) proves `E612.Odd.Cross.Strip.Barrier.obstruction`, ruling this out at **42–65, 68–70, 72 and 73**, even with arbitrary rational prices and no slope restrictions. All 2,496 transitions of the 29 witnesses are checked, including the unrounded fees. For example, at rank 42 a 63-step path runs from $(507,31)$ to $(5,547)$ and has cost $-131$. After scaling by $8/(r+1)$, both reserves together allow 1,932 while the required decrease is 2,096.

These are open paths. They give no closed graph counterexample. A stronger, cut-dependent endpoint payment or an additional state distinguishing possible predecessors is required to retain a price method at these ranks. This obstruction does not extend to the other ten ranks below 81 by any result here.

## Reproduction

Use the [public v27 reproduction instructions](https://github.com/Ivaj1/erdos-612-even-case/blob/a4310f4e8b5a209ae6aafdbbe091818156447e54/REPRODUCE-V27.md) for the pinned toolchain and the inherited data archive. In a clean v27 source checkout, verify `sha256sum -c SHA256SUMS-v27` before applying the additive patch. Install the v27 archive with `python3 fetch-v27.py --install`. Apply the compressed patch from the repository root or extract the changed-file ZIP there. Then run

~~~sh
cd lean
lake exe cache get
bash tools/odd/build-v28.sh --prepare
lake env lean OddFanTests.lean > /tmp/odd-v28-audit.txt
python3 tools/odd/check_v28.py /tmp/odd-v28-audit.txt
bash tools/odd/replay-v28.sh
~~~

In an existing v27 workspace with verified inputs, `bash tools/odd/build-v28.sh --resume` generates the new binaries and builds the target. On the already prepared v28 tree use `bash tools/odd/build-v28.sh`. The direct target is `LEAN_NUM_THREADS=1 lake build Odd.FanFinish`. The default build omits the theorem. For a regeneration and byte comparison without repeating the Lean reductions, use `bash tools/odd/build-v28.sh --regenerate` in a prepared tree.

The [complete binary manifest](lean/tools/odd/fan/binary-inputs.csv) records the path, consumer, byte count, SHA-256 and storage class for all 134 direct inputs, totalling 1,412,535,478 bytes, plus the two historical reserve sources. The 63 new streams total 144,492,562 bytes and can all be regenerated from tracked code. No new binary needs distribution. Lake does not detect changes to data read by the elaborator. A checksum mismatch must be resolved first. If any input has changed since compilation, restore the pinned data and use `bash tools/odd/build-v28.sh --fresh` to clean and rebuild project artifacts, then repeat the audits. Do this on a machine with adequate space. The serial wrapper uses Python 3.10+ with assertions enabled, Bash, C++17, Lean 4.37.1 and the pinned Mathlib version.

For queries and verification of the evidence delta use

~~~sh
python3 tools/odd/fan/query.py --check
python3 tools/odd/fan/query.py 46 8
python3 tools/odd/fan/query.py 116 --d 3123
python3 tools/odd/fan/query.py 117 9
python3 tools/odd/fan/query.py 10 10
python3 tools/odd/fan/query.py 10 11
~~~

## Continuation and measured limits

The [small-rank queue](out/odd-v28/next-rime.csv) gives 52 tested candidate blocks covering 116–192. The first row is the v28 pilot, already included above. Reproduce the integer construction with `python3 tools/odd/rime/queue.py --recompute`. The 51 remaining rows cover 117–192. The [v24 study](out/odd-v24/study.csv) gives 53 further blocks from 238 to 458. The final block overlaps the already proved ranks 456–458. The two sets of unpromoted blocks require 1,337,031,037 bytes of input streams alone in these formats. The final 53 account for 137,452,187,950 padded lanes in the v24 study. The rank 42–80 gap is separate.

From `lean/`, `python3 tools/odd/rime/next.py` lists the work including the pilot. A starting rank without flags regenerates the corresponding data in memory, verifies their length and prints their digest. For a further proof run, for example, `python3 tools/odd/rime/next.py --verify 117` or `python3 tools/odd/rime/next.py --verify 238` on a machine with sufficient space. This writes a new source and price stream, builds that module and requests its axiom report. Use a fresh checkout for this continuation if the generated paths have previously been modified. As an independent safeguard, the tool refuses to overwrite a conflicting file. Integration, updated checksums and a new evidence audit are separate steps. A generated candidate alone changes no table entry.

Lake built all 44 new modules. The 16 multiplier-eight certificates took 290.762 seconds in one Lake invocation. Individual Fan certificate modules took 121–194 seconds apiece, and the pilot at 116 took 269.168 seconds including generation and its axiom report. The largest maximum RSS for a recorded build invocation was 8,979,112 KiB. The audit includes 54 examples and 60 transitive axiom reports. No dependencies beyond `propext`, `Classical.choice` and `Quot.sound` were found.

See [build](out/odd-v28/build.txt), [profile](out/odd-v28/profile.txt), [audit](out/odd-v28/audit.txt) and [replay](out/odd-v28/replay.txt). The cloud machine had four CPU cores by quota, 16 GiB of memory and a 32 GiB filesystem almost full before the run. The working environment reused previous build products. Selected independent replays cover the interfaces and the path proof. The expensive stream modules underwent kernel checking during their builds. `bash tools/odd/replay-v28.sh --all` is an optional additional replay of the new modules. The full clean build and this additional replay were not performed here.

## Related work and review

The rank-two proof is due to [Kenta Kitamura](https://github.com/KitaKen1/erdos-612-lean/tree/66060d98c780b7c75624a3fd613fab4735803d9b). See [Cambie–Jooken, pages 2–3 and Appendix B](https://arxiv.org/pdf/2502.08626) for repeatable layers and finite search, [Chen–Chen, Theorem 2.7](https://arxiv.org/abs/2609.03346) for large-degree counterexamples, and the [earlier provenance notes](PART-II-V2.md). [ToskElCalcetin, UDG4PB](https://erdosproblemaday.com/submission/udg4pb) cites Ivaj's twelve pairs in part (i) and treats a related uniform inequality with a lower bound on the minimum degree. The reported VERIFIED reviews [32W5A4](https://erdosproblemaday.com/submission/32w5a4) and [RT6FPU](https://erdosproblemaday.com/submission/rt6fpu) concern part (i) and part (ii) v3 respectively. They do not review these changes. This work has not been submitted for review.
