# Erdős #612(ii) · Four analytic notes and an addendum

**Ivaj · Partial contribution** based on [v29](../../PART-II-V29.md).

These notes study the cyclic width formulation of the diameter problem for graphs excluding a clique of order 2r+1. They build on the exact reduction in [ScalarWord](../../lean/Odd/ScalarWord.lean), the [contact test](../../lean/Odd/Contacts.lean), and the accounting in [v17](../../PART-II-V17.md) and [v18](../../PART-II-V18.md). The negative periods used for comparison come from the earlier work cited in the notes.

1. [Bilinear bounds, a nine-triple pattern and a radial obstruction](Erdos612-ii-nota-analitica.md) (Spanish). The rank-12 calculation concerns one specific pattern at multiplier 10. The obstruction excludes a restricted family of prices.
2. [Open paths and integer contacts](Erdos612-ii-extremos.md) (Spanish). At multiplier 9 the endpoint estimate holds from rank 16. Two path estimates cover the classes specified in sections 3 and 4. From rank 28 a deficient cyclic word would require a width y with 3y ≥ 56r + 56.
3. [Mixed paths and compensation by intervals](Erdos612-ii-mixtos.md) (Spanish). For $t=9$ and $r\ge16$, arbitrary mixtures of steps with $p+q+w\ge27$ are covered, including sums 27 and 28. A deficient scalar word must have a single doubly marked window satisfying all three inequalities below.

$$
p+q+w<27,\qquad 3y\ge56r+56,\qquad 10y>189r-90.
$$

For $r\ge119$, the interval criterion in sections 4 and 5 of the third note is sufficient under its coverage and budget hypotheses. Section 7 of the fourth note gives a single admissible path that exceeds that budget, even if its profile may be chosen specifically for the path.

## Fourth note and addendum

The [fourth note on transport](Erdos612-ii-transporte.md) and its [addendum on the central segment](Erdos612-ii-tramos.md) are in Spanish. They concern $t=9$. A negative step has $p+q+w<27$. The endpoint reserves and marked cuts are those defined in the fourth note.

| Range | Result |
|---|---|
| $r\ge71$ | The segment from the first negative step through the last has nonnegative cost after adding its two endpoint reserves, with an explicit positive margin. Its intermediate steps may occur in any order. See (A) and (B) in the addendum. |
| $r\ge231$ | The fourth note gives a transport bound on the longer segment from the first through the last step of sum at most 27. Its estimate (11) quantifies the remaining losses. |
| $r\ge320$ | Any deficient cyclic word must have a doubly marked window with both $p+q+w<27$ and $y>19r-32$. See `Tall.forced` in [Tall.lean](Tall.lean). |
| $r\ge500$ | In the addendum's moving profile estimate (E), all steps with $q\ge13$ have zero interior loss. Any remaining interior loss requires $S>12r$ and $\lvert D\rvert\ge9r-12$ at both cuts. |

**What remains open.** The central margin alone need not cover the two outer segments. The admissible [8,524-layer example](junction.py) at $r=4000$ exceeds both the profile budget and the uniform central margin. Its actual endpoint reserves cover the path, and the entire word has positive surplus. This example rules out an automatic compensation argument. A complete analytic proof for multiplier 9 and a full analytic classification across multipliers remain open.

**Verification.** The cyclic application in the second note is a paper argument. The third note verifies the cyclic deduction from scalar contacts in [Cycle.lean](Cycle.lean). The fourth note also verifies the cyclic height bound in Lean. The transport and central segment estimates combine Lean lemmas, exact rational area checks in Python and written arguments constructing the profiles and applying them to paths. The graph reduction is cited from the earlier work. This research is independent of the global integration build.

## Reproduction

Use Lean 4.37.1 with its standard library, Python 3 and a POSIX shell. Run the following commands in this directory. The [manifest](SHA256SUMS) covers all files here except itself.

```sh
sha256sum -c SHA256SUMS
sh reproduce5.sh
```

[reproduce5.sh](reproduce5.sh) calls [reproduce4.sh](reproduce4.sh), builds 25 modules including shared dependencies and runs two audits. The recorded outputs [audit4.txt](audit4.txt) and [audit5.txt](audit5.txt) report 29 and 20 axiom checks respectively. [transport.py](transport.py) and [moving.py](moving.py) check the rational inequalities. [junction.py](junction.py) checks the 8,524 cyclic contacts and the signed costs. Keep Python assertions enabled. No historical certificate build is required.

### Earlier notes

For the first two notes, use the following commands.

```sh
lean Bilinear.lean
lean NineArc.lean
lean Radial.lean
python3 check_612_arcs.py
lean -o Endpoint.olean Endpoint.lean
lean -o Seams.olean Seams.lean
lean -o ContactRuns.olean ContactRuns.lean
LEAN_PATH=. lean Audit.lean
python3 verify_seams.py
```

For the third note, run the following commands from this directory. The script builds 14 modules including three shared dependencies, then runs [Audit3.lean](Audit3.lean). The [recorded third audit](audit3.txt) lists 24 axiom checks and the main statements.

```sh
sh reproduce.sh
```

The first two recorded audits are [audit-612.txt](audit-612.txt) and [audit.txt](audit.txt).

**AI assistance.** OpenAI's ChatGPT and Codex assisted with mathematical exploration, drafting, Lean proofs, example checks and preparation of these materials.
