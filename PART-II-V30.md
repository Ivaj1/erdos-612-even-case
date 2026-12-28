# Erdős 612(ii) · Joint check of the original graph statement

The joint run on x86-64 Ubuntu in WSL2 succeeded. [E612.Odd.Keel.original](lean/Odd/KeelFinish.lean) gives an unconditional equivalence for all integers $r\ge2$, $t\ge1$, $d=t(3r-1)$. This result supersedes the earlier missing-cache report and the pending status in v29. It is a computer-assisted classification using certificates, including the lower ranges. A table-free analytic argument is a separate question.

For a fixed admissible pair, let $P(r,t)$ mean that there exist $C\in\mathbb R$ and $N\in\mathbb N$ such that every finite connected $K_{2r+1}$-free simple graph on $n\ge N$ vertices with minimum degree **equal** to $d$ satisfies $\operatorname{diam}(G) \le (3r-1)n/(rd)+C$. Both constants precede the quantifier over graphs. The theorem gives $P(r,t)$ if and only if $r$ appears in the row for $t$.

| $t$ | Allowed $r$ within the domain |
| --- | --- |
| 1 through 9 | all |
| 10 | $r\le9$ or $r=12$ |
| 11 | $r\le15$ |
| 12 and 13 | $r\le7$ |
| 14 | $r\le6$ |
| 15 and 16 | $r\le4$ |
| 17 through 21 | $r\le3$ |
| 22 and above | $r=2$ |

To evaluate a pair, read the row for its multiplier and test the rank directly. No search or inventory download is needed for lookup. The proof of the rule uses certificates.

This includes all 6,906,875 entries of the historical finite window and the remaining infinitely many admissible pairs. No case is left conditional on external certificate verification. The last 333 cases at $t=9$ cover $42$–$80$, $117$–$192$ and $238$–$455$. All 143 Keel data modules were compiled in the ordinary project tree. Their object lengths match the old isolated record. Lengths and hashes support reproducibility. The Lean proofs check the mathematical predicates.

## Scope of verification

The source pin was `b8ba05871c379ce3e0a1283d93b1163fd02bbcf0`. All Lean files match public main at `71baed5e799acf8ef8b99dbde0dd730934a16f93`. The [original integration helper](out/odd-v30-wsl/integrate.py.txt) at `4b50e877a7a6e4fc51dccab5631fda95ef26b6e7` fixes the fresh import path. Under Lean 4.37.1 an incomplete first directory named Odd hides the remaining Odd imports. The helper links the whole required Odd dependency set into its scratch directory. No theorem, certificate or input manifest was edited.

* Lean compiled the 2,006 prerequisites in dependency order with the pinned Mathlib cache, directly using `lean -R . -o` for each source. A new search root was used to compile the joining module and its tests. The two reserve files are additional to the 277 direct binary inputs (2,763,938,083 bytes). [Input checks and table comparison](out/odd-v30-wsl/inputs-query.txt) are separate from the proof.
* See the [complete joint transcript](out/odd-v30-wsl/integration.txt), [types and axiom lists](out/odd-v30-wsl/axioms.txt), [audit validation](out/odd-v30-wsl/validation.txt) and [17 examples](out/odd-v30-wsl/examples.csv). The audit validates 24 declarations against the permitted axioms `propext`, `Classical.choice`, `Quot.sound`. In particular $(10,10)$ is false and $(10,11)$ is true.
* [Leanchecker replay](out/odd-v30-wsl/replay.txt) was limited to `Odd.KeelFinish` and `OddKeelTests`. The project dependencies had just been compiled with Lean. No second replay of the entire import tree or separate external review was performed.

The [v29 report](PART-II-V29.md) retains the prior attributions. Related work by [ToskElCalcetin, UDG4PB](https://erdosproblemaday.com/submission/udg4pb) studies a uniform bound assuming a lower bound on minimum degree and cites Ivaj’s twelve pairs in part (i). The statement checked here fixes the minimum degree exactly.

## Reproduction

**Public sources.** Ivaj, with AI assistance from Astra Max (proofs and joint run) and Astra Medium (source, inventory and transcript checks and packaging). No human review is claimed. The recovery checkpoint was `ce44b43567a831201abfd05b0cd719f41b204483`. The public edition retains the existing main history, including the v29 documentation. It omits host management scripts and the private development history. The [public helper](lean/tools/odd/keel/integrate.py) changes only the Git comparison base from the original v29 commit to the [public v29 tag](https://github.com/Ivaj1/erdos-612-even-case/releases/tag/erdos-612-v29) with identical tree `e0d90ee8ecef022b3ab0b62217834245eb6d174a`. The recorded entrypoint hash for the original helper can be checked against the preserved copy as shown below.

Use a full Git clone with history on Linux, Bash, Python 3.10+ with assertions enabled, C++17, Lean 4.37.1 and the pinned Mathlib. The [v27 input tag](https://github.com/Ivaj1/erdos-612-even-case/releases/tag/erdos-612-v27-inputs) supplies archives through [fetch-v27.py](fetch-v27.py). The [v29 sources and data generators](lean/tools/odd/keel/) are included here. See [the earlier guide](REPRODUCE-V29.md) for resource requirements. Start in a clean directory and use a new checkout when binary inputs change. Lake does not track those reads. Use the v30 manifest for this checkout because the historical manifests describe earlier documentation.

~~~sh
git clone --branch erdos-612-v30 https://github.com/Ivaj1/erdos-612-even-case.git
cd erdos-612-even-case
sha256sum --quiet -c SHA256SUMS-v30
(cd out/odd-v30-wsl && sha256sum -c SHA256SUMS)
(cd lean && sed 's|  tools/odd/keel/integrate.py$|  ../out/odd-v30-wsl/integrate.py.txt|' ../out/odd-v30-wsl/entrypoint-sources.sha256 | sha256sum -c -)
python3 lean/tools/odd/keel/validate.py --global-audit out/odd-v30-wsl/axioms.txt
python3 lean/tools/odd/keel/query.py --check
python3 fetch-v27.py --install
cd lean
lake exe cache get
export LEAN_NUM_THREADS=1
bash tools/odd/build-v29.sh --fresh
~~~

After the fresh build, or directly with the exact 2,006 prerequisite objects and matching inputs and dependencies already available, run the following from `lean/`. This is the ordinary-cache entry point tested in this run.

~~~sh
python3 tools/odd/keel/inputs.py
python3 tools/odd/keel/query.py --check
python3 tools/odd/keel/integrate.py --run
~~~

The last command checks the manifests, builds `Odd.KeelFinish` and `OddKeelTests`, checks the axiom log and runs `leanchecker --verbose Odd.KeelFinish OddKeelTests`. Bare `lake build` omits this target. The fresh Lake wrapper and alternative isolated-cache mode were not run again. The compiled cache stays on the build machine.

## Measurements

The [compiler output](out/odd-v30-wsl/KeelFinish.txt) for the joining module was empty on success. [Final object hashes](out/odd-v30-wsl/final-objects.sha256) are relative to the scratch directory recorded in the transcript. The [module list](out/odd-v30-wsl/modules.csv) and [summary](out/odd-v30-wsl/summary.json) give the recorded values. Successful prerequisite processes consumed 133686.919 CPU seconds. The elapsed time from the first prerequisite start through the final audit was 39282 seconds (10 h 54 min 42 s), including interruptions and pauses. The 2,006 ordinary objects total 15195433304 bytes. The highest sampled build group usage was 16377 MiB. The requested 8 GiB host reserve was breached. At the sampled minimum of 5410 MiB free, the project group was already paused and occupied 668 MiB. The monitor used only the project’s temporary group. The task paused under memory pressure and recovered completed modules from the journal. [Object fingerprints](out/odd-v30-wsl/objects.tsv) describe this run and need not be portable across different build paths.

The part (i) proofs are unchanged. This publication checks the saved evidence and sources without repeating the joint build.
