# Erdős #612(ii) · Analytic notes I–CXXXVII and an addendum

**Ivaj · Partial analytic results** building on [v29](../../PART-II-V29.md). The [computer-assisted v30 classification](https://github.com/Ivaj1/erdos-612-even-case/blob/903bf41302955df80c158a96cb5d61b223f6ac4a/PART-II-V30.md) is separate.

**Latest notes** · [CXXXIII–CXXXVII](notes-133-137/README.md) · [Classification from rank 300](notes-133-137/134.md) · [Two-slope transport](notes-133-137/137.md) · [Audit](notes-133-137/AUDIT.md)

**Previous notes** · [CXXVIII–CXXXII](notes-128-132/README.md) · [Classification from rank 360](notes-128-132/notes/131-clasificacion-360.md) · [Cyclic witnesses](notes-128-132/notes/130-negativos-360.md) · [Audit and diagonal correction](notes-128-132/AUDIT.md)

**Earlier notes** · [CXXV–CXXVII](notes-125-127/README.md) · [Eight from rank 200](notes-125-127/notes/127-ocho-desde-200.md) · [Audit](notes-125-127/AUDIT.md) · [Lean interfaces](notes-125-127/checks/AuditHeight.lean)

**Earlier notes** · [CXIX–CXXIV](notes-119-124/README.md) · [Two negative families](notes-119-124/notes/121-giro-central-doce-catorce.md) · [Endpoint balances](notes-119-124/notes/124-reservas-de-ocho-y-nueve.md) · [Audit](notes-119-124/AUDIT.md)

**Earlier notes** · [CXVII–CXVIII](notes-117-118/README.md) · [Transport between marked layers](notes-117-118/notes/117-transporte-entre-marcas.md) · [Window density](notes-117-118/notes/118-densidad-de-ventanas.md) · [Audit and correction to two costs in CI](notes-117-118/AUDIT.md)

**Earlier notes** · [CXV–CXVI](notes-115-116/README.md) · [Reflection and transport](notes-115-116/notes/115-reflexion-y-transporte.md) · [Chains of shared reserves](notes-115-116/notes/116-cadenas-y-reparto-interior.md) · [Audit](notes-115-116/AUDIT.md)

**Earlier notes** · [CXII–CXIV](notes-112-114/README.md) · [Transport radius](notes-112-114/notes/112-radio-de-transporte.md) · [Five negative families](notes-112-114/notes/113-dos-mitades.md) · [Strict alternation](notes-112-114/notes/114-alternancia-cerrada.md) · [Audit](notes-112-114/AUDIT.md)

**Earlier notes** · [CX–CXI](notes-110-111/README.md) · [Obstruction and simultaneous payments](notes-110-111/notes/110-obstruccion-y-pagos-paralelos.md) · [A 41-layer construction](notes-110-111/notes/111-cuatro-desde-32.md) · [Audit](notes-110-111/AUDIT.md)

**Earlier notes** · [CVIII–CIX](notes-108-109/README.md) · [Three hybrid proofs](notes-108-109/notes/108-precio-de-cinco-capas-y-fase-tres.md) · [Optimal allocation between neighbours](notes-108-109/notes/109-reparto-optimo-en-dos-pasos.md) · [Audit](notes-108-109/AUDIT.md)

**Earlier notes** · [CVI–CVII](notes-106-107/README.md) · [Multiplier ten from rank 130](notes-106-107/notes/106-reparto-local-y-diez-desde-130.md) · [One price and bounded debt](notes-106-107/notes/107-precio-unico-y-deuda-acotada.md) · [Checks and scope](notes-106-107/AUDIT.md)

**Earlier notes** · [CIV–CV](notes-104-105/README.md) · [Disjoint interval criterion and loss at a single level](notes-104-105/notes/105-intervalos-disjuntos-y-niveles.md) · [Checks and scope](notes-104-105/AUDIT.md)

**Earlier collection** · [XXI–CIII and earlier bounds](notes-21-103/README.md) · [Note CIII](notes-21-103/notes/103-criterio-alternante.md) · [Catalogue](notes-21-103/CATALOG.md) · [Verification](notes-21-103/AUDIT.md). Earlier sections record the ranges available at the time of each note.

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

## Fifth note

[Endpoint reserves and a fixed potential for multiplier nine](Erdos612-ii-potencial.md) (Spanish) gives two bounds for $t=9$. [Download the verification package](Erdos612-ii-potencial-Lean.zip) for the note, its dependencies, the rational data, both Python verifiers and the Lean sources.

* **All ranks $r\ge700$.** A single [rational potential](compact700.json) on 150 vertices and 274 triangles covers both outer segments and every mixture of marked steps. The proof is hybrid. The triangulation and the 48,563 separations use external exact arithmetic in [check_field.py](check_field.py) and [dual.py](dual.py). The earlier [v18 surface](../../PART-II-V18.md) covered $r\ge1600$ using a different reserve.
* **All ranks $r\ge71$.** The transport argument covers any segment whose first and last steps each have sum at most 27. If payment for a whole path fails, at least one end oriented toward the center has a nonempty outer segment of positive steps with $A>9r$ and $B<2r$. The [area check](sector.py) uses 286 labels and 62 rational intervals. The criterion covers the 8,524-layer example. In a new [2,446-layer example](examples6.py) at $r=500$, the sufficient condition fails at both selected cuts even though the word has positive surplus.

The [seven new Lean modules](reproduce6.sh) prove local estimates and the cyclic implication *given* the field hypotheses. The concrete field uses the geometric argument and the external checks above. See the [19 axiom checks](audit6.txt) and [numerical outputs](controls6.txt). The fifth note leaves $16\le r<700$ outside its uniform proof for $t=9$. A complete analytic proof of the classification across multipliers remains open.

## Sixth note

[Dominant triples and open cuts](Erdos612-ii-ternas-y-cortes.md) (Spanish) gives a partial algebraic reduction. [Download the standalone package](Erdos612-ii-ternas-y-cortes-Lean.zip) for the note, source files, checks and their recorded outputs.

* For a positive periodic width word satisfying the centered contact conditions (1), let $u_i=a_{i-1}+a_i+a_{i+1}-d>0$ and $b_i=a_i-ru_i$. When $d=t(3r-1)\le 2r^2+3r$, [signedContacts](Bridge.lean) bounds $(3r-1)(rtN-\sum_i a_i)$ above by the sum of $b_{i-1}+b_i+b_{i+1}$ over centers with $b_i>0$ and $u_i\ge u_{i-1}+u_{i+1}$. This includes $t=9$ from $r=12$.
* For $t=9$ and $r\ge16$, a [positive contribution](Critical.lean) occurs exactly when $u_i\ge14$ and $u_{i-1}+u_i+u_{i+1}\le27$. A gap of at least two positions with no such interior center has nonpositive total balance if, at each endpoint with positive balance, its width plus the adjacent exterior width is at most $14r+17$. The threshold is sharp for this local implication.
* The signed upper bound can be positive even for a word with surplus. Global compensation remains open in this approach. The fifth note's hybrid result for $t=9$ from $r=700$ still stands. This note gives no uniform proof for $16\le r<700$ and does not change the classification.

The [audit](Audit7.lean) covers the scalar results. All [30 axiom queries](audit7.txt) report only Lean's standard axioms. The sharpness and obstruction families have written proofs and [exact checks](controls7.py) of selected [examples](examples7.txt). The graph equivalence comes from earlier work. The standalone build does not test the integrated graph project.

## Seventh note

[Exterior reserve, phase changes and period length](Erdos612-ii-reserva-exterior.md) (Spanish) studies positive periodic width words satisfying the integer contact conditions. The [standalone package](Erdos612-ii-reserva-exterior-Lean.zip) includes the manuscript, proofs, controls and recorded outputs.

* For every $r\ge2$ and $t\ge1$, [external](External.lean) strengthens the sixth note's signed inequality by including a symmetric reserve at free low positions. The allocation leaves half a unit of excess capacity at each such position simultaneously. It uses no quadratic upper bound on the degree. The half unit is sharp for these demands and this choice of triples.
* For $t=9$ and $r\ge16$, [necessary](Joint.lean) proves that a deficient word of period $N$ would satisfy **both** $8N\ge29r+67$ and $80N\ge297r-157$. The same word must contain a negative-cost interval of length $n$ between consecutive small cuts as defined in (6), with $52n>84r+305$ and $27040n>47502r-292942$. Its selected contributions must also exceed the symmetric reserve by at least $3r-1$.
* For $(r,t)=(12,10)$, [cycleBound](Pattern12.lean) gives width surplus at least $\lceil m/2\rceil$ for $m$ arcs satisfying the specific nine-triple pattern and connector equations in section 7. It reuses six earlier local exclusions.

Lean verifies the scalar inequality, joint necessary conditions and conditional arc bound. The exact oriented reserve identity on the whole word, the assembly of the connector families and the extension of the slope obstruction to all real slopes use written arguments. The examples rule out a single constant slope for the local payment rule at each rank in section 6. Both example families have positive width surplus. Compensation across long intervals remains open in this approach. The previous classification still uses certificates, including at lower ranks. The graph equivalence is cited from the earlier project.

## Eighth to tenth notes

These [three manuscripts and their Lean sources](notes-08-10/) use the scalar word reduction cited above for connected finite simple graphs with no clique of order 2r+1 and minimum degree exactly t(3r−1). The main estimates below concern t = 9 and r ≥ 16.

8. [Interval compensation](notes-08-10/Erdos612-ii-compensacion.md). The required average follows if every marked step with excess triple p+q+w ≤ 30 has p,w ≥ 4. The note also proves the oriented reserve identity for general t and scalar bounds for t = 1,2 from r = 2 and t = 3 from r = 16. The obstruction at r = 200 and r ≥ 19,801 concerns separate payments using F(A)−F(B) for the specified triples and connectors. The manuscript supplies the padding argument and extension from scaled integer inequalities to real prices.
9. [Rational transfer](notes-08-10/Erdos612-ii-transferencia.md). One piecewise rational potential covers every marked step (`Spine.transfer`). It pays for closed marked orbits and, with endpoint reserves, paths with max(A,B) ≤ 8r−14 and A+B ≤ 10r−20 at both ends. Arbitrary open ends may lack credit.
10. [Runs and physical gaps](notes-08-10/Erdos612-ii-huecos.md). In units of excess minus nine per layer, every marked run has balance at least −7(r−1)/4 and every gap at least −8. For 3k+1 layers with all k+1 separator widths bounded by H ≤ 2r, the gap balance is at least max(k−8, 12k−max(H−r,0)−40). Only the local separator lemma extends here to odd t ≥ 5 with r ≥ 2t−2.

Lean proves sufficient conditions for spacing and periodic credit allocation (`Spacing.generous`, `Spacing.funded`). The manuscript explains how to combine the finite checks and apply the allocation to the 1,388-layer example at r = 200. Its successive balances are −35, −6, −35 and +4,765. The first three blocks cannot pay for themselves, yet the word has positive total balance. This rules out requiring each gap and its two immediate neighbors to suffice. **A universal credit allocation remains unproved.** These partial results retain the lower-range certificates in the earlier classification.

### Reproducing notes 8–10

Use Lean 4.37.1 with Std, Python 3 and a POSIX shell. Run the following from this directory, or skip the first line in the extracted [standalone ZIP](Erdos612-ii-huecos-Lean.zip). The separate directory preserves both versions of `Reach.lean`. Each script builds in a fresh temporary directory and compares axiom queries and example outputs against the included records.

```sh
cd notes-08-10
sha256sum -c SHA256SUMS
sh reproduce9.sh
sh reproduce10.sh
sh reproduce11.sh
```

The three scripts correspond to notes 8, 9 and 10 respectively. A clean build of the 74 distinct proof modules with shared dependencies built once reproduced all three audits (216 queries using at most propext, Classical.choice and Quot.sound) and all three Python outputs. These local checks use the earlier graph reduction as a separate result.

## Notes XI–XX

[Spanish index and reproduction guide](notes-11-20/Erdos612-ii-XI-XX.md) · [Download all ten notes and proof packages](notes-11-20/Erdos612-ii-XI-XX.zip) · [File hashes](notes-11-20/SHA256SUMS)

These are partial analytic arguments. The [v30 computer-assisted classification](https://github.com/Ivaj1/erdos-612-even-case/blob/erdos-612-v30/PART-II-V30.md) is separate. The new Lean files work with periodic positive integer widths and excesses, with both neighboring contributions counted even in short periods. The graph interpretation uses the earlier scalar equivalence and contact test cited above. For connected finite simple graphs excluding a clique of order 2r+1, the minimum degree is exactly t(3r−1).

* **Multipliers 1–4.** [XII](notes-11-20/Erdos612-ii-tres.md) and [XIII](notes-11-20/Erdos612-ii-cuatro.md) prove that every admissible word of length n has mass at least rtn for all r ≥ 2 (`E612.Quartet.joined`).
* **Multiplier 10.** [XVII](notes-11-20/Erdos612-ii-diez.md) gives an explicit deficient cycle for every r ≥ 500. `E612.Ten.cyclic` proves periodicity, the contact conditions and strict deficit. This construction does not explain the rank-12 exception.
* **Multiplier 9.** For r ≥ 16, [XI](notes-11-20/Erdos612-ii-circulacion.md), [XVIII](notes-11-20/Erdos612-ii-presupuesto.md), [XIX](notes-11-20/Erdos612-ii-extremos.md) and [XX](notes-11-20/Erdos612-ii-niveles.md) give necessary conditions for a deficient cycle. In particular `E612.Pass.transport` forces at least one link with a gap between successive red steps. If b counts such links, L is total red loss and Z counts marked steps of sum 27 in those links, then
  $$L+\frac{24}{25}Z\ge\frac{34r-427}{42}b+3.$$
  This leaves open how to compensate all losses jointly. [XV](notes-11-20/Erdos612-ii-flancos.md) and [XVI](notes-11-20/Erdos612-ii-oblicuo.md) constrain individual steps from ranks 500 and 1,500 respectively. The two necessary witnesses need not be the same step.

[XIV](notes-11-20/Erdos612-ii-interaccion.md) rules out two restricted pricing schemes with the specified reserve for r ≥ 105. Lean verifies the rational version. The extension to real prices is in the manuscript. The family of length 5022M−2 in XIX and the interpretation of the three long examples in XX rely on written arguments with exact Python checks. These examples are separate from the general cyclic inequalities proved in Lean. The notes do not replace the lower-range certificates or give a complete analytic proof for multipliers 5–8.

### Reproducing XI–XX

Use Lean 4.37.1 with Std, Python 3 and a POSIX shell. Start inside `notes-11-20` or the unpacked download. Extract each proof archive separately. The script numbers run one ahead of the note numbers.

```sh
set -e
sha256sum --quiet -c SHA256SUMS
i=12
for name in circulacion tres cuatro interaccion flancos oblicuo diez presupuesto extremos niveles
do
  python3 -m zipfile -e "Erdos612-ii-$name-Lean.zip" "check-$i"
  (cd "check-$i" && sha256sum --quiet -c SHA256SUMS && sh "reproduce$i.sh")
  i=$((i+1))
done
```

The ten scripts compile 480 modules counting repeated dependencies, then check 402 axiom queries and ten Python outputs against the records. Note XX alone accounts for 103 modules and 49 queries. All ten scripts reproduced the supplied outputs in separate clean builds with Lean 4.37.1. Seven declarations used no axioms. The others used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The public index updates the draft label. All ten manuscripts and their individual proof archives retain the supplied bytes.

## Notes XXI–CIII

For every integer $r\ge2$ and $t\ge1$, [Quoin.criterion](notes-21-103/src/Q/QuoinTest.lean) characterizes absence of a deficient word by one integer price on ordered width pairs. It suffices to pay for nonempty open segments whose interior counts alternate between $\le r$ and $>r$, starting and ending low. This includes one layer and allows arbitrarily long odd segments. The [three-layer closure](notes-21-103/src/Q/QuoinClose.lean) and the [necessary variation at multiplier nine](notes-21-103/src/C/CantMain.lean) are explained in [CIII](notes-21-103/notes/103-criterio-alternante.md).

The [summary](notes-21-103/README.md) distinguishes unconditional word theorems from arguments using geometry and external rational comparisons. Lean proves the positive word bounds for multipliers through six at every rank, seven from 65, and nine from 2,000. It supplies negative words for every multiplier at least ten from rank 500 and every multiplier at least 58 from rank three. The joint rule from rank 500 in [Chords.fiveHundred](notes-21-103/src/J/JoinFive.lean) assumes two price hypotheses. An analytic proof covering the full classification remains open.

From this directory, with Lean 4.37.1 and Python 3.10 or later, run

```sh
cd notes-21-103
sha256sum --quiet -c SHA256SUMS
python3 verify.py 103
```

The [reproduction guide](notes-21-103/AUDIT.md) also covers a clean build of XI–CIII. Existing notes and proof packages are reused in place.

## Notes CIV–CV

[CIV](notes-104-105/notes/104-empalmes-y-redistribucion.md) gives a five-layer redistribution rule and rules out separable prices $F(x)-G(L)$ for $r\ge11,\ t\ge6$. [CV](notes-104-105/notes/105-intervalos-disjuntos-y-niveles.md) proves that for $r\ge3,\ 1\le t\le r+2$ the eventual bound is equivalent to a packing inequality for **every** pair-admissible word. A violation yields a fully admissible deficient word of period $N(N+1)$.

For $t=9$ each open alternating component with positive loss at one level has at most 33 layers. The bound is 27 at $(16,9)$ and $(12,10)$. Whole periods and segments in CIII may be longer. These reductions leave the analytic ranges unchanged. See the [proof map and reproduction instructions](notes-104-105/README.md).

## Notes CVI–CVII

[CVI](notes-106-107/notes/106-reparto-local-y-diez-desde-130.md) gives a deficient word with full contacts at $t=10$ for every integer $r\ge130$. This extends the uniform construction of [LXV](notes-21-103/notes/065-diez-240.md) by 110 ranks, 130 through 239.

[CVII](notes-106-107/notes/107-precio-unico-y-deuda-acotada.md) proves that for $r\ge2$, $t\ge1$ and $t(3r-1)<4r^2$, absence of a deficient word is equivalent to the existence of a smooth integer price on ordered width pairs passing a propagation test. The debt cap is $\lceil 3t/2\rceil$, hence 14 at $t=9,\ r\ge16$ and 15 at $(12,10)$. It places no bound on period length. A uniform construction of such prices for the positive families is still needed for this approach. See the [audit and reproduction guide](notes-106-107/AUDIT.md).

## Notes CVIII–CIX

[CVIII](notes-108-109/notes/108-precio-de-cinco-capas-y-fase-tres.md) proves the positive bound at $(r,t)=(12,10),(16,9),(30,9)$ by a **hybrid argument**. Lean derives the result for cycles of arbitrary length from local inequalities. External integer checks establish those hypotheses for the proposed prices. At $(12,10)$ the same checks give the boundary condition selecting $U_3$ for every `hand` in CI. At $(30,9)$ the price needs a third stage. These proofs use no v30 classification certificates and give no interpolation between ranks 16 and 30.

[CIX](notes-108-109/notes/109-reparto-optimo-en-dos-pasos.md) gives an optimal simultaneous allocation of capacity to adjacent sites in every admissible cyclic word for $r\ge2$, $t\ge1$. The remaining comparison of unpaid demand against unused capacity is global. A purely analytic proof of the full classification remains open. See the [proof map and checks](notes-108-109/AUDIT.md) and [reproduction guide](notes-108-109/README.md).

## Notes CX–CXI

[CX](notes-110-111/notes/110-obstruccion-y-pagos-paralelos.md) rules out a real potential on two widths satisfying the three simultaneous conditions of CIX at $t=9$, $r\ge10^{65}$. The passage from a potential to a scaled profile is a written argument. Lean rules out that profile. A separate exchange theorem preserves the optimum of adjacent payments on arbitrary signed integer cycles. The sign of the global balance still requires a further argument.

[CXI](notes-110-111/notes/111-cuatro-desde-32.md) constructs an admissible cycle of length 41 with strictly positive deficit at $r=4$ for every $t\ge32$. This lowers the sufficient uniform threshold from 58. The [audit](notes-110-111/AUDIT.md) details the overlap with earlier constructions, the [length proof](notes-110-111/checks/AuditCycle.lean) and a separate check over all 4,032 affine classes. See the [reproduction guide](notes-110-111/README.md).

## Notes CXII–CXIV

[CXIII](notes-112-114/notes/113-dos-mitades.md) constructs admissible cycles of length $6r-5$ with deficit exactly one for $r=5,6,7,8,9$ and every $t$ at least $22,30,36,46,54$, respectively. Propagation by $4r-2$ at $r\ge5$ requires a seed of the specified form. The 102 pairs below 58 include four consequences of XCV by scaling.

[CXII](notes-112-114/notes/112-radio-de-transporte.md) gives an equivalent interval transport test for $1\le t\le\min(r,21)$ with a radius linear in $r$. Interval lengths remain unrestricted. At $t=9$, [CXIV](notes-112-114/notes/114-alternancia-cerrada.md) exhibits a strictly alternating cycle with positive width surplus requiring distance greater than $6k$ for $k\ge1$ and $r\ge2035k+23$. It also bounds the oscillation required of a correcting price. The six-layer identity yields a sufficient condition given a common price. Its existence remains open. See [scope and reproduction](notes-112-114/README.md) and [checks](notes-112-114/AUDIT.md).

## Notes CXV–CXVI

For $r\ge2$ and $1\le t\le r$, [CXV](notes-115-116/notes/115-reflexion-y-transporte.md) reduces the absence of a deficient cyclic word to simultaneous capacity tests. [CXVI](notes-115-116/notes/116-cadenas-y-reparto-interior.md) removes the individual limits. Every finite chain of shared funds must cover its intervening demands, including chains with repetitions and the single-fund case. This condition is also sufficient. Equivalently there must be a common half-integer split for each oriented interior pair across all its continuations.

Each interior demand contributes at least two units after accounting for both boundaries. The explicit split leaves three possible types of violation. At $(12,10)$ two paths exhaust one reserve and fix six prices in any feasible budget. These results give no new uniform threshold or bound on the period. See [scope and reproduction](notes-115-116/README.md) and [audit](notes-115-116/AUDIT.md).

## Notes CXVII–CXVIII

[CXVII](notes-117-118/notes/117-transporte-entre-marcas.md) gives sufficient conditions on all sliding windows of an admissible cyclic word. At $(r,t)=(12,10)$ a width at most five in every four consecutive layers guarantees $\sum a_i\ge120N$. The [audit](notes-117-118/AUDIT.md) also gives the two corrected connecting costs in the exposition of CI, section 3.

For $t=9$, $r\ge16$, write $E=\sum a_i-9rN$ and count in $W$ all cyclic starts of four consecutive widths strictly greater than $r-6$. [CXVIII](notes-117-118/notes/118-densidad-de-ventanas.md) proves $N\le360E+7200W$ for every admissible word of period $N>0$. Thus $7200W\le N$ suffices for nonnegative surplus. Individual gaps can have negative cost even with positive total surplus. A full analytic classification remains open. See [reproduction instructions](notes-117-118/README.md).

## Notes CXIX–CXXIV

Write $E=\sum_i a_i-rtN$ for the surplus of an admissible cyclic word of period $N$. [CXIX](notes-119-124/notes/119-transporte-en-franjas.md) gives sufficient conditions on step-three progressions and sliding windows at $t=9$, $r\ge16$. At $(12,10)$, [CXX](notes-119-124/notes/120-dos-centros-en-doce.md) proves $E\ge0$ if every cyclic window of eight layers contains a width at most five.

[CXXI](notes-119-124/notes/121-giro-central-doce-catorce.md) constructs words with $E=-m$ for every positive integer $m$ when $t=12m,\ r\ge57$ or $t=14m,\ r\ge58$. These refute the diameter bound via the earlier graph reduction.

[CXXII](notes-119-124/notes/122-nueve-franja-ancha-y-balance-global.md) proves $E\ge0$ at $t=9$, $r\ge320$ if all widths are at least $r-5$, with a weaker condition on marked cuts. [CXXIII](notes-119-124/notes/123-ocho-reserva-por-tramo.md) gives a joint bound for open runs at $t=8$, $r\ge200$. [CXXIV](notes-119-124/notes/124-reservas-de-ocho-y-nueve.md) gives an oriented endpoint inequality for both multipliers from $r=16$ and a positive uniform credit per endpoint from $r=26$. Interior sums are signed. The bound alone does not establish a universal sign. The [audit](notes-119-124/AUDIT.md) and [reproduction guide](notes-119-124/README.md) explain the scope of the partial results.

## Notes CXXV–CXXVII

At $t=8$, [CXXV](notes-125-127/notes/125-ocho-precio-de-altura.md) proves the cyclic mean bound for $r\ge250$ and [CXXVII](notes-125-127/notes/127-ocho-desde-200.md) lowers the threshold to **200**. Every positive period is allowed. The triple identities and adjacent pair inequalities suffice. Lean proves the bound, including 67 steps of a single arithmetic recurrence shared by every $r\ge200$. The earlier graph reduction then gives the eventual upper bound $|V|/(8r)+O_r(1)$ for connected $K_{2r+1}$-free graphs of minimum degree exactly $8(3r-1)$. The example at $r=150$ only obstructs the proposed price.

[CXXVI](notes-125-127/notes/126-union-de-precios-por-niveles.md) combines potentials over changing levels. Its written application at $t=9$ retains the threshold 2000 from note C. The [audit](notes-125-127/AUDIT.md) explains the graph interface, the remaining finite arithmetic and the [clean reproduction](notes-125-127/README.md). A uniform analytic proof of the entire classification remains open.

## Notes CXXVIII–CXXXII

For every integer $r\ge360$ and $t\ge1$ with $d=t(3r-1)$, [CXXXI](notes-128-132/notes/131-clasificacion-360.md) obtains the eventual diameter bound exactly when $t\le9$. The graph class consists of finite connected $K_{2r+1}$-free simple graphs with minimum degree equal to $d$. The bound is $|V|/(rt)+O_{r,t}(1)$. The argument combines earlier results, written proofs and exact finite arithmetic uniform in the rank. It uses no v30 inventory. The [positive results](notes-128-132/README.md) for $t=7,8,9$ start at ranks $40,115,360$ respectively.

[Marsh.eleven](notes-128-132/src/MarshWhole.lean) produces a deficient cyclic word with full integer contacts in Lean for every $r\ge360$ at $t=11$. Profile calculations and the application of the other eight formulas at $12\le t\le57$ use external arithmetic. The [audit](notes-128-132/AUDIT.md) explains the correction at zero crossings, the graph interface and the [reproduction procedure](notes-128-132/README.md). The combined statement is a partial analytic result. Uniform coverage of all smaller ranks remains open by this method.

## Notes CXXXIII–CXXXVII

The [five notes](notes-133-137/README.md) lower the sufficient positive thresholds for $t=7,8,9$ to $r=16,92,300$ respectively. For $r\ge300$ and positive integral $t$, the eventual bound holds exactly for $t\le9$. The argument combines local Lean results, written proofs and exact external arithmetic without the v30 inventory. The [audit](notes-133-137/AUDIT.md) describes the common projection, the two-slope induction and the remaining limits. A uniform analytic proof for all ranks remains open.

## Reproduction for notes 1–7

Use Lean 4.37.1 with its standard library, Python 3.10 or later and a POSIX shell. Run the following commands in this directory. The [manifest](SHA256SUMS) covers the earlier material and pins the manifests for [XXI–CIII](notes-21-103/SHA256SUMS), [CIV–CV](notes-104-105/SHA256SUMS), [CVI–CVII](notes-106-107/SHA256SUMS), [CVIII–CIX](notes-108-109/SHA256SUMS), [CX–CXI](notes-110-111/SHA256SUMS), [CXII–CXIV](notes-112-114/SHA256SUMS), [CXV–CXVI](notes-115-116/SHA256SUMS), [CXVII–CXVIII](notes-117-118/SHA256SUMS), [CXIX–CXXIV](notes-119-124/SHA256SUMS), [CXXV–CXXVII](notes-125-127/SHA256SUMS), [CXXVIII–CXXXII](notes-128-132/SHA256SUMS) and [CXXXIII–CXXXVII](notes-133-137/SHA256SUMS).

```sh
sha256sum -c SHA256SUMS
sh reproduce8.sh
```

[reproduce8.sh](reproduce8.sh) compiles 25 proof modules in a clean temporary directory, including ten earlier dependencies. It compares [49 axiom queries and the theorem signatures](audit8.txt) and [exact controls](examples8.txt) against the recorded outputs. Keep Python assertions enabled. The ZIP has its own manifest. The ten shared sources in this checkout retain an extra trailing newline from their original publication.

For the sixth note, run

```sh
sh reproduce7.sh
```

[reproduce7.sh](reproduce7.sh) builds the sixth note alone in a fresh temporary directory, using 13 modules and Lean’s standard library. It compares both the audit and the Python controls against their recorded outputs. Keep Python assertions enabled. To reproduce the fifth note separately, run

```sh
sh reproduce6.sh
```

[reproduce6.sh](reproduce6.sh) runs the checks for the earlier transport notes, compiles the seven fifth-note modules, runs [Audit6.lean](Audit6.lean) and executes the four fifth-note Python checks. To run just the new exact arithmetic checks, use the following commands with assertions enabled.

```sh
python3 check_field.py
python3 dual.py
python3 sector.py
python3 examples6.py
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
