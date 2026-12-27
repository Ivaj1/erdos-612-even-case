# Erdős #612(ii) · Two analytic notes

**Ivaj · Partial contribution** based on [v29](../../PART-II-V29.md).

These notes study the cyclic width formulation of the diameter problem for graphs excluding a clique of order 2r+1. They build on the exact reduction in [ScalarWord](../../lean/Odd/ScalarWord.lean), the [contact test](../../lean/Odd/Contacts.lean), and the accounting in [v17](../../PART-II-V17.md) and [v18](../../PART-II-V18.md). The negative periods used for comparison come from the earlier work cited in the notes.

1. [Bilinear bounds, a nine-triple pattern and a radial obstruction](Erdos612-ii-nota-analitica.md) (Spanish). The rank-12 calculation concerns one specific pattern at multiplier 10. The obstruction excludes a restricted family of prices.
2. [Open paths and integer contacts](Erdos612-ii-extremos.md) (Spanish). At multiplier 9 the endpoint estimate holds from rank 16. Two path estimates cover the classes specified in sections 3 and 4. From rank 28 a deficient cyclic word would require a width y with 3y ≥ 56r + 56.

**Verification boundary.** Lean checks local inequalities, conditional path results and contact lemmas. The cyclic application in the second note is a paper argument using the earlier accounting. The notes leave mixed paths open and do not establish the full analytic classification. This contribution is independent of the global integration build.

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

The recorded audits are [audit-612.txt](audit-612.txt) and [audit.txt](audit.txt). The Python scripts check finite examples. No historical certificate build is required.

**AI assistance.** OpenAI's ChatGPT and Codex assisted with mathematical exploration, drafting, Lean proofs, example checks and preparation of these materials.
