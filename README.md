# Erdős Problem 612 · Diameter and minimum degree

This repository studies both parts of the [1989 conjecture, pp. 78–79](https://users.renyi.hu/~p_erdos/1989-28.pdf#page=6) for connected graphs of fixed minimum degree exactly $d$. The additive constant may depend on $r,d$ and is uniform in the order of the graph.

* **Part (i)** has a complete explicit classification with twelve true pairs. See the table below.
* **[Part (ii)](PART-II-V27.md)** has a complete computational classification by exact certificates. **439 affirmative cases still depend on external checks.** No human review of v27 is claimed.

## Part (ii) · Odd forbidden clique

For $K_{2r+1}$-free graphs, put $d=t(3r-1)$ with $r\ge 2$ and $t\ge 1$. The question is whether $D\le n/(rt)+O(1)$ as $n$ grows. [OddAsymptotic.lean](lean/OddAsymptotic.lean) proves that the answer equals the Boolean computed in [OddClassification.lean](lean/OddClassification.lean), including an explicit order threshold.

### V27 classification

The [v10 inventory](out/odd-v10/pending.csv) contains 6,906,875 pairs. All have affirmative answers by the recorded evidence. **6,906,436** have Lean kernel proofs, **439** have only external integer certificates and **zero** are unevaluated. The classification by certificates is as follows.

| Rank $r$ | All affirmative multipliers $t$ |
|---|---|
| 2 | All positive integers |
| 3 | 1–21 |
| 4 | 1–16 |
| 5, 6 | 1–14 |
| 7 | 1–13 |
| 8, 9, 12 | 1–11 |
| 10, 11, 13, 14, 15 | 1–9 and 11 |
| 16 and above | 1–9 |

[Wide.original](lean/Odd/WideFinish.lean) proves the equivalence in Lean outside the three inclusive ranges below. `Wide.exact_reduction` identifies exactly the remaining proof obligation for the global equivalence. In particular, for $r\ge456$ Lean proves the bound holds exactly when $1\le t\le9$.

| $t$ | Ranks with external evidence only | Count | Evidence |
|---|---|---:|---|
| 8 | 46–85 | 40 | C11 |
| 9 | 42–192 | 151 | C11 |
| 9 | 208–455 | 248 | 63 integer certificate blocks |

[Chamber.all_remaining](lean/Odd/ChamberFinish.lean) rules out a particular family of affine price models for these cases. This obstruction concerns the method. It leaves the graph classification and evidence levels from [v26](PART-II-V26.md) unchanged.

Download the [Spanish offline reader](out/odd-v26/consulta.html) or inspect the [CSV](out/odd-v26/intervals.csv) and [v27 inventory](out/odd-v27/inventory.json). From the repository root, the examples below return an external positive and a kernel positive respectively.

```sh
python3 lean/tools/odd/wide/query.py 42 --d 1125
python3 lean/tools/odd/wide/query.py 456 9
```

**Reproduction** · Follow the [input and cache instructions](REPRODUCE-V27.md) before building `Odd.ChamberFinish`. The default build omits this target. See the [input bundle](https://github.com/Ivaj1/erdos-612-even-case/releases/tag/erdos-612-v27-inputs) and [SHA-256 manifest](lean/tools/odd/wide/binary-inputs.csv).

Astra Max generated the v15–v27 work and reports an incremental v27 build, replay of seven new modules, 52 axiom reports and 11 examples. Astra Medium checked the source packages, inventory, inherited archives and reader. The numbered reports below describe earlier snapshots. Their base identifiers refer to the original working snapshots.

[v14](PART-II-V14.md) · [v15](PART-II-V15.md) · [v16](PART-II-V16.md) · [v17](PART-II-V17.md) · [v18](PART-II-V18.md) · [v19](PART-II-V19.md) · [v20](PART-II-V20.md) · [v21](PART-II-V21.md) · [v22](PART-II-V22.md) · [v23](PART-II-V23.md) · [v24](PART-II-V24.md) · [v25](PART-II-V25.md) · [v26](PART-II-V26.md) · [v27](PART-II-V27.md)

### Multiplier five and rank 18

The [v10 report](PART-II-V10.md) establishes **377 additional positive cases**. The theorem [five_original](lean/OddDilation.lean) proves the diameter bound for $t=5$ at every admissible rank. The [classification theorems](lean/Odd/DilationInventory.lean) now cover every multiplier for $2\le r\le18$. The bound also holds for $t=6$ from rank 81 and for $t=7$ from rank 279.

### Boundary estimates and the pair relaxation

The [v9 report](PART-II-V9.md) and [graph statements](lean/OddShear.lean) establish **2,151,173 additional positive cases** across five intervals. The first ranks covered by the new proofs are 99, 134, 518, 462,872 and 6,443,719 for multipliers 5 through 9 respectively.

[Mirror.exact_reduction](lean/OddMirror.lean) gives an equivalence for the pair relaxation only. Absence of a profitable loop implies the diameter bound for graphs of minimum degree exactly $d$ by `Mirror.sufficient`. A negative loop in the relaxation still needs the [five-width test](PART-II-V6.md) to yield a graph counterexample.

### Hexagonal averaging and rank 17

The [v8 report](PART-II-V8.md) and [Lean entry point](lean/OddHex.lean) establish **4,523,790 additional positive cases**. Five certificates complete rank 17. Hexagonal averaging proves the bound for $t=8$ from rank 633,137 and for $t=9$ from rank 8,424,353. Of the 150 other successful exploratory scans still pending in v8, the v10 proofs covered 27. See the v27 inventory for current evidence.

### Compensation across residue classes

The [v7 report](PART-II-V7.md) and [Lean entry point](lean/OddDischarge.lean) give new inequalities for compensating local deficits and transferring mass within residue classes modulo three. For $r\ge17$ and $5\le t\le9$, the diameter bound is equivalent to the absence of a witness satisfying the new restrictions.

At $r=12{,}633{,}106$ and $t=9$, any deficit period with $3\mid n$ must have **$n\ge22{,}265{,}850$**. This was a conditional lower bound in v7. The v8 result for $t=9$ now rules out such periods at this rank. The three v7 obstructions concern local proof strategies and have positive surplus.

### A five-layer criterion

The [v6 report](PART-II-V6.md) and [Lean entry point](lean/OddScalar.lean) give an equivalent test. The bound fails exactly when a cyclic sequence of positive layer widths passes the local tests on every five consecutive layers and has mean below $rt$. For fixed $t$, the number of states is $O(d^2)$. This estimate concerns state count only.

For $r\ge17$ and $5\le t\le9$, the graph estimate is $D+1\le n/(rt)+H/(r+1)$, where $H$ counts exceptional layer pairs defined in the report. The report also gives conditions for interpolation between ranks. Five obstructions limit the rank descent method and left the then-current inventory unchanged.

For ranks 10, 11, 13, 14 and 15 the answers at $t=9,10,11,12$ are true, false, true, false. At $t=10$ the answers for $r=9,10,11,12$ are true, false, false, true.

### Earlier readers

The [Spanish calculator](lean/tools/odd/explorar-v5.html) and `ExportProgress.lean` retain the historical v5 inventory and can report newly settled cases as unevaluated. The exact procedure `Progress.resolve` covers all admissible inputs. Its [general criterion](lean/Odd/PaletteTest.lean) uses two integers per layer. For $L=(2d+1)(d+1)$ letters there are $L^2$ states and at most $L^3$ triple constraints. This is polynomial in the numerical degree $d$. It can still be prohibitively expensive for large degrees.

The [v5 report](PART-II-V5.md) explains the construction. The [cycle appendix](PART-II-CYCLES.md) proves limitations of a specific certificate method under stated assumptions. The obstructions leave the graph inventory unchanged.

Earlier work includes [Czabarka, Singgih and Székely](https://arxiv.org/abs/2009.02611), [Cambie and Jooken](https://arxiv.org/abs/2502.08626) on repeatable layers, [Kitamura](https://github.com/KitaKen1/erdos-612-lean) on the $K_5$ bound and a $K_7$ counterexample, and [Chen and Chen](https://arxiv.org/abs/2609.03346) on large-degree counterexamples. The general conjecture had already been refuted.

Astra Max generated the v12–v14 results and supplied the logs. For v14, Max reports incremental builds, 467 new library modules replayed with `leanchecker`, 78 transitive axiom reports and 51 examples. Astra Medium matched the patch chain to the archive and checked the inventory and readers. See [v14 reproduction instructions](PART-II-V14.md#reproduction).

For v11, Astra Max reports an incremental build with 20,081 jobs, 16 new modules replayed with `leanchecker`, 35 transitive axiom reports and 26 examples. Astra Medium matched the patch and archive and checked the table and reader. See [instructions and logs](PART-II-V11.md#reproduction).

For v10, Astra Max reports an incremental build with 20,047 jobs, 48 new modules replayed with `leanchecker`, 61 transitive axiom reports and 30 examples. Astra Medium matched the patch against the archive and inspected the statements and inventory. See [instructions and logs](PART-II-V10.md#reproduction-and-attribution).

For v9, Astra Max reports an incremental build with 19,949 jobs, 120 new modules replayed with `leanchecker`, 58 transitive axiom reports and 26 examples. Astra Medium matched the patch against the archive and inspected the statements and inventory. See [instructions and logs](PART-II-V9.md#reproduction-and-scope).

For v8, Astra Max reports an incremental build with 19,705 jobs, 42 transitive axiom reports, 25 examples and kernel replays for 20 modules. Astra Medium matched the patch on public v7 against the archive and inspected the statements. See [instructions and logs](PART-II-V8.md#reproduction).

For v7, Astra Max reports an incremental build with 19,659 jobs, 101 theorem axiom reports, 12 examples and kernel replays for 15 new modules. Astra Medium matched the patch against the archive and inspected the statements. See [instructions and logs](PART-II-V7.md#reproduction-and-scope-of-checking).

For v6, Astra Max reports an incremental build with 19,627 jobs, kernel replays for 32 new modules, 140 axiom reports and 21 examples. The width test also reproduced 74 v5 counterexamples. Astra Medium matched the archive against the patch and inspected the statements. See [reproduction instructions and logs](PART-II-V6.md#reproduction).

Astra Max generated the part (ii) results and reports a staged build and kernel replays for 166 new v5 theorem modules and the separate cycle module. Together the two suites give 96 axiom reports and 60 examples. Astra Medium contributed the [asymptotic bridge](lean/OddAsymptotic.lean), reproduced the [v3](REVIEW-V3.md) and [v4](PART-II-V4.md#recorded-checks) checks, and matched the v5 archive against its patch, inventory and offline viewer. These are AI checks. Independent human review and priority remain unconfirmed.

## Part (i) · Even forbidden clique

Erdős, Pach, Pollack and Tuza (1989) conjectured: if a connected graph with n vertices and minimum degree d contains no K_{2r}, and (r−1)(3r+2) divides d, then its diameter is at most 2(r−1)(3r+2)/(2r²−1) · n/d + O(1).

**Theorem.** Write d = t(r−1)(3r+2). The conjecture is **false** for all r ≥ 2, t ≥ 1 except in twelve cases, and in these twelve cases it is **true**:

| r | graphs | true for d = | false for |
|---|---|---|---|
| 2 | K_4-free | 8 | 16, 24, 32, … |
| 3 | K_6-free | 22, 44 | 66, 88, … |
| 4 | K_8-free | 42, 84 | 126, 168, … |
| 5 | K_10-free | 68, 136 | 204, 272, … |
| 6, 7, 8, 9, 10 | K_{2r}-free | 100, 138, 182, 232, 288 (t = 1) | every t ≥ 2 |
| ≥ 11 | K_{2r}-free | – | every t ≥ 1 |

The constant in O(1) may depend on r and d; in the true cases the additive constant 1 is enough. It was known (Czabarka, Singgih, Székely 2021) that the conjecture is false when d is large compared with r; they left the range d ≤ 2(2r−3)(r−1)(3r+2) open.
See [PROOF.md](PROOF.md) for the part (i) argument and earlier results.

## Lean verification for both parts

**For v27 use the [reproduction guide](REPRODUCE-V27.md).** The following commands document the earlier v14 target. From `lean/`, after `lake exe cache get`, run the following to prepare the four generated inputs, build `OddWeave` and check v14. The generated inputs require about 510 MiB in addition to the build cache. See the [v14 instructions](PART-II-V14.md#reproduction) before rebuilding modified certificate data.

```sh
bash tools/odd/build-v14.sh
bash tools/odd/audit-v14.sh
bash tools/odd/replay-v14.sh
```

The default build proves the whole classification for part (i).
[Classification.lean](lean/Classification.lean) combines the original
negative theorem, the original certificate for d = 8, and eleven new
kernel-checked tables. The degree theorem `E612.erdos612_even_classification`
uses the unchanged predicate `EvenConjAt` and lists all twelve pairs.
`E612.erdos612_eppt_classification` includes the asymptotic threshold in
the [1989 statement, page 78](https://users.renyi.hu/~p_erdos/1989-28.pdf#page=6).

```sh
cd lean
lake exe cache get
bash tools/odd/build-v5.sh
lake env lean Tests.lean
lake env lean OddTests.lean
lake env lean OddFurtherTests.lean
lake env lean OddInfiniteTests.lean
lake env lean OddReducedTests.lean
lake env lean OddProgressTests.lean
lake build Odd.JointCycles
lake env lean JointCyclesTests.lean
lake env lean OddScalarTests.lean
lake env lean OddDischargeTests.lean
lake env lean OddHexTests.lean
lake env lean OddShearTests.lean
lake env lean OddDilationTests.lean
lake env lean OddCatalogTests.lean
lake env lean --run ExportProgress.lean 12633107 9
lake env lean --run ExportProgress.lean 12633107 10
```

The staged script ends with `lake build`. The example commands return `true` and `false`, respectively. Allow several hours for a cold build and replay. See [reproduction instructions](PART-II-V5.md#reproduction) for certificate regeneration and kernel checks.

See [verification notes](lean/VERIFICATION.md) for the reduction, the
table format, kernel replay, and optional regeneration. All proof inputs
are included in the repository.

## Part (i) review history

[Erdős Problem a Day submission 0skk0b](https://erdosproblemaday.com/submission/0skk0b)
was marked VERIFIED on 23 December 2026 for [the earlier version](https://github.com/Ivaj1/erdos-612-even-case/tree/dc1321593eb09052227e9edadd90186bea4269b0).
That review rebuilt the Lean project and independently recomputed the tables.
At that point eleven positive cases still relied on external computations.

The [part (i) update](https://github.com/Ivaj1/erdos-612-even-case/commit/4bbbb908d1b61ce1180dd8d576d0e0df20a69b62) added kernel proofs for those eleven
cases and combined both directions in Lean. The [build and audit logs](out/lean)
record local checks of the updated formalisation. The earlier review does
not cover these changes. No independent human review is claimed.

**Files**

- [PROOF.md](PROOF.md): proof, finite checks, what was known. [BLOCKS.md](BLOCKS.md): Lemmas 1 to 3 and the first tables.
- `python check_all.py` (standard library, seconds): all false cases.
- `python check_lower.py 3 1` (numpy, under a minute): the true case r = 3, d = 22, in Python.
- `lower/`, `verify/`, `second/` (Rust, no packages), `run_all.sh`; outputs in `out/`. The first eight cases take seconds to minutes; r = 9 and 10 take longer and need up to a few GB of memory.
- `lean/` uses Lean 4.37.1 and Mathlib v4.37.1. The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

The original part (i) proof and formalisation were produced by Claude (Anthropic) at the request of Ivaj. The remaining positive cases and classification were formalised with Codex. Corrections are welcome in the issues.
