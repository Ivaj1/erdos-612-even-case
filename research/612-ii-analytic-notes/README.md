# Erdős #612(ii) · Three analytic notes

**Ivaj · Partial contribution** based on [v29](../../PART-II-V29.md).

These notes study the cyclic width formulation of the diameter problem for graphs excluding a clique of order 2r+1. They build on the exact reduction in [ScalarWord](../../lean/Odd/ScalarWord.lean), the [contact test](../../lean/Odd/Contacts.lean), and the accounting in [v17](../../PART-II-V17.md) and [v18](../../PART-II-V18.md). The negative periods used for comparison come from the earlier work cited in the notes.

1. [Bilinear bounds, a nine-triple pattern and a radial obstruction](Erdos612-ii-nota-analitica.md) (Spanish). The rank-12 calculation concerns one specific pattern at multiplier 10. The obstruction excludes a restricted family of prices.
2. [Open paths and integer contacts](Erdos612-ii-extremos.md) (Spanish). At multiplier 9 the endpoint estimate holds from rank 16. Two path estimates cover the classes specified in sections 3 and 4. From rank 28 a deficient cyclic word would require a width y with 3y ≥ 56r + 56.
3. [Mixed paths and compensation by intervals](Erdos612-ii-mixtos.md) (Spanish). For $t=9$ and $r\ge16$, arbitrary mixtures of steps with $p+q+w\ge27$ are covered, including sums 27 and 28. A deficient scalar word must have a single doubly marked window satisfying all three inequalities below.

$$
p+q+w<27,\qquad 3y\ge56r+56,\qquad 10y>189r-90.
$$

For $r\ge119$, the interval criterion in sections 4 and 5 of the third note is sufficient under its stated coverage and budget hypotheses. Whether those hypotheses can always be met remains open. Section 6 gives a limitation on using one fixed profile for all words.

**Verification boundary.** The cyclic application in the second note is a paper argument. The third note verifies the cyclic deduction from the scalar contact conditions in [Cycle.lean](Cycle.lean) and the conditional interval bound in [Insert.lean](Insert.lean). The graph reduction is cited from the earlier work. A complete analytic proof remains open for multiplier 9. These results give no full classification for the other multipliers and are independent of the global integration build.

## Reproduction

Run in this directory with Lean 4.37.1, its standard library and Python 3. A POSIX shell is assumed.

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

For the third note, run the following commands from this directory. The [manifest](SHA256SUMS) covers all three notes and their supporting files. The script builds 14 modules including three shared dependencies, then runs [Audit3.lean](Audit3.lean). The [recorded third audit](audit3.txt) lists 24 axiom checks and the main statements.

```sh
sha256sum -c SHA256SUMS
sh reproduce.sh
```

The first two recorded audits are [audit-612.txt](audit-612.txt) and [audit.txt](audit.txt). The Python scripts check finite examples. No historical certificate build is required.

**AI assistance.** OpenAI's ChatGPT and Codex assisted with mathematical exploration, drafting, Lean proofs, example checks and preparation of these materials.
