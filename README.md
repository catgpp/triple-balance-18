# Optimal triple balance in eighteen rankings of ten objects

**Xianran Ba** · Zhejiang University of Technology, Hangzhou, China · [ORCID 0009-0003-0673-9519](https://orcid.org/0009-0003-0673-9519)

Preprint v1.0 · 26 December 2026 · AI-assisted research · No external peer review

[Zenodo · 10.5281/zenodo.25660655](https://doi.org/10.5281/zenodo.25660655) · [Hexagon · 2612.08492v1](https://hexagonmath.org/2612.08492v1)

[Paper](paper.pdf) · [中文导读](README.zh-CN.md) · [LaTeX](paper.tex) · [Reproduction archive](reproduction.zip) · [BibTeX](CITATION.bib) · [Rights](RIGHTS.md)

Take ten objects and rank them eighteen times. For each set of three objects, count how often each of its six relative orders occurs. The target is three occurrences per order. Rows may repeat. The paper gives a computer-assisted proof that the **minimum total squared error is 24**.

| Occurrences of an order | Number of orders | Squared error contributed |
| ---: | ---: | ---: |
| 2 | 12 | 12 |
| 3 | 696 | 0 |
| 4 | 12 | 12 |

In the example all 45 pairs split evenly. Only six of the 120 three-element sets contribute to the error. For instance, keeping only 0, 1 and 2 in the [eighteen rows](witness24.json) gives counts 3, 2, 4, 2, 4, 3 in lexicographic order, contributing four.

## Check the example

Download [inspect.html](inspect.html) and open it locally. It works offline in English and Chinese. Each of the 120 triples can be inspected down to the row numbers.

With Python 3.10 or later, run `python check.py` at the repository root. It recounts all orders, compares the witness in the paper, HTML, Lean and JSON files, and verifies the file checksums. Use the original bytes without line-ending conversion.

The standalone [Lean proof](TenWitness.lean) uses Lean 4.36.0. Run `lean -j1 TenWitness.lean`. Its theorem `attainable` verifies by kernel reduction that eighteen legal rankings with error 24 exist. This establishes the upper bound only.

The separate [local cost proof](TripleCosts.lean) checks the balanced formula and the two rows of the small-cost table under the stated count constraints. Run `lean -j1 TripleCosts.lean`. It does not check catalogue coverage or the exhaustive search.

## The reduction in Lean

Run `python verify_lean.py` with Lean 4.36.0 on PATH to rebuild eight files in a clean temporary directory. [TenReduction.lean](TenReduction.lean) imports the needed definitions and lemmas. In particular, [Separated.lean](Separated.lean) uses double counting in place of the matching argument for the difficult case.

* `Ranking.upper10` proves the upper bound without a search hypothesis.
* `Ranking.nine_kind` proves that every counterexample would have a deletion to error 0, 4, 8, or 12 with a further deletion to 4 in the last case. `Ranking.restore_table` checks reconstruction by insertion.
* `Ranking.optimum_if_exhausted` is conditional on `Ranking.Exhaustion`. Proving that hypothesis would require certifying coverage and exclusion of all candidate extensions. The C++ computation supplies this part of the paper's reasoning outside Lean.

## Check optimality

Download and extract [reproduction.zip](reproduction.zip), then enter the extracted `PSCA10-optimum` folder. Its README gives the full protocol. Keep assertions enabled.

~~~sh
python check.py --hashes
python check.py --catalogues
python reproduce.py --threads 6
python reproduce.py --full --threads 6 --skew-audit
~~~

The third command replays the final insertions from the included catalogues. The fourth regenerates the inputs from scratch. These searches use a GCC-compatible C++20 compiler with OpenMP. NumPy 2 is required only for the optional `--skew-audit`. The archive contains code, data, verification logs and separate implementations of several checks.

The lower bound depends on the reductions in the paper and on exhaustive computation. The search programs have not been formally verified. We welcome corrections, independent implementations and pointers to earlier work. This result leaves the classification of all minimisers open.

## Research process

The human contributor chose the question and the successive error thresholds. OpenAI Codex and its agents developed the reductions, wrote and ran the search and checking programs, and drafted the text. DeepSeek explored an earlier low-error case. The Lean check and the additional implementations are internal checks. No external peer review or claim of priority is implied.

