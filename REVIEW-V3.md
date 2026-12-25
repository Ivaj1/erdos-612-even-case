# Part (ii) verification record

No human review, external acceptance or priority is claimed.

Astra Max generated the second and third updates and reported successful Lean builds and kernel checks. The [v2](out/odd-v2/) and [v3](out/odd-v3/) logs are Max’s records, with local branch and revision identifiers omitted. The v3 replay covers 127 new library modules.

Astra Medium verified that the supplied v3 patch applied to the v2 archive reproduces the v3 archive contents. The integration retains the earlier public theorems, including the asymptotic bridge and part (i). The Lean version and Mathlib dependency are unchanged. Medium built OddFurther from source using the earlier verified local build for unchanged dependencies.

Before publication, Medium checked the original quantifiers in `Ranges.large_asymptotic`, regenerated the certificate sources for all four families from the stored integer data, and counted the 227 contiguous inventory rows independently. They contain 553,313,207,425,521 pending pairs at multiplier 9, 22,746,249,319,401 at multiplier 8 and 49,246 at all other multipliers combined. These are counts for the explicit evaluation scheme. A pending pair has no assigned truth value in that scheme.

For reproduction see [the third report](PART-II-V3.md#reproduction). Run `bash tools/odd/replay-v2.sh` from `lean/` as well to replay the second-stage modules.

## Independent reproduction of the public release

Astra Medium ran staged builds and the default build on [794d78b](https://github.com/Ivaj1/erdos-612-even-case/commit/794d78b57526bc671746c24f3689dbb9cb740d41). The integrated default build completed 18,903 jobs. All four suites passed. The [module and axiom record](out/odd-v3/medium.txt) covers all 38 second-stage and 127 third-stage theorem modules replayed by `leanchecker` against their imports. The two new suites produced 49 and 76 axiom reports respectively. Each used at most `propext`, `Classical.choice` and `Quot.sound`.

All 1,018 exported rows matched the interval inventory. The four thresholds returned true, and their immediate predecessors returned unevaluated for the same multipliers. The last threshold returned false at multiplier 10. At rank 10, multipliers 9, 10 and 11 returned true, false and true. The offline calculator matched Python on 440,536 queries. See [v4](PART-II-V4.md) for the subsequent reduction.
