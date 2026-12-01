# Percolation after Anthropic

[![CI](https://github.com/nitromannitol/percolation-after-anthropic/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/percolation-after-anthropic/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/percolation-after-anthropic/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/percolation-after-anthropic/actions/workflows/comparator.yml)

The connection inequalities conjectured by Kozma and Nitzan compare the probabilities of several vertices being joined by open paths.
This repository proves the inequalities in Lean, extends them to independent hyperedges, and proves that Bernoulli site percolation on `ℤᵈ`, `d ≥ 3`, has no infinite cluster at criticality.
The conjectures and questions come from

> Gady Kozma and Shahaf Nitzan,
> [*A reduction of the θ(p_c)=0 problem to a conjectured inequality*](https://arxiv.org/abs/2401.12397),
> arXiv:2401.12397 (2024).

The accompanying manuscript, [`docs/kn-results.pdf`](docs/kn-results.pdf)
([LaTeX](docs/kn-results.tex)), states the results with the numbering of Kozma and Nitzan.

Every theorem below is proved, with no `sorry` and only the standard axioms. None takes a result
from the literature as a hypothesis. The development builds on
[Anthropic's formalization of `θ(p_c) = 0` for bond percolation](https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation),
a git dependency pinned to one commit, whose notice is kept in [`NOTICE`](NOTICE).

## The results

In Bernoulli percolation on a finite graph, each edge `e` is open independently with probability
`p_e`. Write `x ↔ y` when an open path joins `x` and `y`, `o ↔ A` when `o` is joined to some vertex
of a set `A`, `C_x` for the open cluster of `x`, and `E[X; B]` for `E[X 1_B]`. Kozma and Nitzan
showed that Conjecture 3 below implies that critical bond percolation on `ℤᵈ` has no infinite
cluster. They posed five conjectures and four questions; there is no Conjecture 5 and no
Question 6. In every statement, `o` and `b` are vertices and `A` is a nonempty set of vertices.

- **Conjecture 1.** `P(o ↔ b) ≥ P(o ↔ A) · min_{x∈A} P(x ↔ b)`.
- **Conjecture 2.** `P(o ↔ b) ≥ min_{x∈A} P(o ↔ A, x ↔ b)`, and its stronger form, display (3):
  `P(o ↔ b, o ↔ A) ≥ min_{x∈A} P(o ↔ A, x ↔ b)`.
- **Conjecture 3.** For every `ε > 0` there is `δ > 0` such that, on every finite graph, if
  `P(o ↔ A) > 1 − δ` and `P(x ↔ b) > 1 − δ` for every `x ∈ A`, then `P(o ↔ b) > 1 − ε`.
- **Conjecture 4.** For every monotone cluster property `f`,
  `E[f(o); o ↔ A] ≥ min_{x∈A} E[f(x); o ↔ A]`. Here `f(x)` depends only on `C_x`, increases with
  it, and takes the same value at the two ends of an open edge.
- **Conjecture 6.** Let `a` minimize `P(x ↔ b)` over `A`, and let `e = {v, w}` be an edge with
  `P(x ↔ b) ≥ P(x ↔ A) P(a ↔ b)` for `x = v, w` (display (39)). Then
  `P^e(v ↔ b) ≥ P^e(v ↔ A) P^e(a ↔ b)`, where `P^e` sets `p_e = 1`.
- **Question 5.** Are there weights `c_x ≥ 0` on `A`, summing to one and not depending on `b`, with
  `P(o ↔ b) ≥ Σ_{x∈A} c_x P(o ↔ A, x ↔ b)` for every `b`?
- **Questions 7, 8 and 9.** Does `P(o ↔ b, o ↔ A) ≥ P(o ↔ A, a ↔ b)` (display (41)) hold when `a`
  minimizes, over `x ∈ A`, the quantity `P(x ↔ b)` (Question 7), `P(x ↔ b, o ↮ A)` (Question 8),
  or `P(x ↔ b)` with the edges at `o` closed (Question 9)?

The development proves Conjectures 1, 2, 3, 4 and 6 and answers Questions 5, 7 and 9 yes. It
refutes Question 8 under the reading that every minimizing vertex must work, by a four-vertex
graph. Several forms are stronger than asked: in Conjecture 4 the minimizer can be chosen before
conditioning, and Conjecture 6 holds without the hypotheses of display (39).

The development then proves the inequality of Conjecture 1 for independent hyperedges. In this
model each hyperedge, a set of vertices, is open independently, and two vertices are joined when a
chain of open hyperedges connects them. Site percolation is a model of this kind, with one
hyperedge per vertex. This inequality gives the main theorem.

**Theorem.** Let `d ≥ 3`, and let each vertex of `ℤᵈ` be open independently with probability `p`.
Let `θ_site(p)` be the probability that the open cluster of the origin is infinite, and
`p_c = inf {p : θ_site(p) > 0}`. Then `θ_site(p_c) = 0`.

The proof explores the lattice with the hyperedge inequality and shows that if `θ_site(p) > 0`,
then `θ_site(q) > 0` for some `q < p`.

## The main theorems in Lean

The main theorem is in [`Hypergraph/FinalCriticality.lean`](Hypergraph/FinalCriticality.lean):

```lean
KNAll.Site.site_no_percolation_at_critical (d : ℕ) (hd : 3 ≤ d) :
  thetaSite d (criticalProbSiteI d) = 0
```

Here `thetaSite d p` is the probability that the open cluster of the origin is infinite, and
`criticalProbSiteI d` is the infimum of `{p ∈ [0,1] | θ(p) > 0} ∪ {1}`, as a point of the unit
interval. The theorem has no hypothesis other than `3 ≤ d`. The same file states it with the
definitions unfolded (`site_no_percolation_at_critical_primitive`) and proves that `0 < p_c < 1`
(`criticalProbSite_mem_Ioo_of_three_le`).

| Result | Lean declaration | File |
| --- | --- | --- |
| Site percolation at `p_c`, `d ≥ 3` | `KNAll.Site.site_no_percolation_at_critical` | [`FinalCriticality.lean`](Hypergraph/FinalCriticality.lean) |
| Inequality for independent hyperedges | `KNAll.Site.FiniteHyperGluingClosed.hyperedgeGluing` | [`FiniteHyperGluingClosed.lean`](Hypergraph/FiniteHyperGluingClosed.lean) |
| Conjecture 1 | `KNAll.conjecture1_holds` | [`Conjectures.lean`](KNConjectures/Conjectures.lean) |
| Conjecture 1, a second proof from the bond library | `KN1Corollary.kozmaNitzan_conjecture1` | [`KozmaNitzanConjecture1.lean`](KNConjectures/KozmaNitzanConjecture1.lean) |
| Conjecture 2 | `KNAll.conjecture2_holds` | [`Conjectures.lean`](KNConjectures/Conjectures.lean) |
| Display (3), the strong form of Conjecture 2 | `KNAll.conjecture2Strong_holds` | [`Conjectures.lean`](KNConjectures/Conjectures.lean) |
| Conjecture 3 | `KNAll.conjecture3_holds` | [`Conjectures.lean`](KNConjectures/Conjectures.lean) |
| Conjecture 4, for increasing functions of the cluster | `KNAll.conjecture4_holds` | [`Conjectures.lean`](KNConjectures/Conjectures.lean) |
| Conjecture 4, minimizer chosen before conditioning | `KNAll.conjecture4Fixed_holds` | [`Conjectures.lean`](KNConjectures/Conjectures.lean) |
| Conjecture 4, for monotone cluster properties | `KNAll.conjecture4_clusterProperty_holds` | [`ClusterProperty.lean`](KNConjectures/ClusterProperty.lean) |
| Conjecture 6 | `KNAll.Guarded.conjecture6_holds` | [`Conjecture6Proof.lean`](KNConjectures/Conjecture6Proof.lean) |
| Conjecture 6, without display (39) | `KNAll.Guarded.conjecture6Strong_holds` | [`Conjecture6Proof.lean`](KNConjectures/Conjecture6Proof.lean) |
| Question 5 | `KNAll.question5_holds` | [`Question5.lean`](KNConjectures/Question5.lean) |
| Question 7 | `KNAll.question7_holds` | [`Conjectures.lean`](KNConjectures/Conjectures.lean) |
| Question 8, every-minimizer reading refuted | `KNAll.not_question8EveryMin` | [`Question8Counterexample.lean`](KNConjectures/Question8Counterexample.lean) |
| Question 9 | `KNAll.question9_holds` | [`Question9.lean`](KNConjectures/Question9.lean) |
| Theorem 4.1 of the manuscript, the conditional comparison | `KNAll.genY_all` | [`Conjectures.lean`](KNConjectures/Conjectures.lean) |

How to read the statements: the finite results are about the vertex set `Fin n`, with edge
probabilities `w : Sym2 (Fin n) → unitInterval` and the product measure `prodBernoulli w`. The
conjectures and questions are closed propositions in
[`Statements.lean`](KNConjectures/Statements.lean), [`Statements6.lean`](KNConjectures/Statements6.lean),
[`Statements9.lean`](KNConjectures/Statements9.lean) and [`Question8Defs.lean`](KNConjectures/Question8Defs.lean),
whose docstrings give the page or display of Kozma and Nitzan. Conjecture 3 is the dependency's
`Percolation.Literature.KozmaNitzan2024_conjecture3`, and Question 5 is stated by its theorem.

## Scope

- **Question 8.** The counterexample is a four-vertex graph in which `P(o ↮ A) = 0` and both
  vertices of `A` minimize. It refutes the reading in which every minimizer must work, not an
  existential choice among tied minimizers.
- **Not in Lean.** Two results of the manuscript. Its Theorem 6.2 on Question 5 bounds the sum by
  `P(o ↔ b, o ↔ A)`; the Lean theorem has the weaker bound `P(o ↔ b)` printed by Kozma and Nitzan.
  Its Theorem 9.4 answers Question 8 positively when `|A| ≤ 2`. The main theorem does not cover
  site percolation in the plane, `d = 2`.
- **Statements that are not literal.** `KNAll.genY_all` gives Theorem 4.1 of the manuscript after
  the real-valued order on the vertices is replaced by a rank in `ℕ` with the same order. The formal
  Conjecture 3 also covers the empty set `A`, and the formal Conjecture 6 the degenerate edge
  `v = w`. The section "Lean Verification" of the [manuscript](docs/kn-results.tex) lists these.
- **The bond result.** `θ(p_c) = 0` for bond percolation on `ℤᵈ`, `d ≥ 2`, is
  `Percolation.Continuity.CSH.percolationContinuity_allDimensions`. It belongs to the dependency,
  not to this repository.

## Checking the proofs

- **No `sorry`.** The library (`KNConjectures/` and `Hypergraph/`) has none. The comparator
  challenge [`PercolationAudit/SiteCriticality/Challenge.lean`](PercolationAudit/SiteCriticality/Challenge.lean)
  contains one intentional `sorry` at the statement, which its solution proves.
- **Standard axioms only.** [`scripts/Audit.lean`](scripts/Audit.lean) prints the axioms of 14
  declarations: the main theorem, `site_phase_transition`, the results on Conjectures 1, 2, 3, 4
  and 6 and Questions 5, 7, 8 and 9, the two gluing inequalities, and the bond result of the
  dependency. Each report is exactly `propext`, `Classical.choice` and `Quot.sound`, and the CI
  workflow fails on `sorryAx`, on any other axiom, or on a missing report.
- **Structural check of the main statement.** [`scripts/acceptance.py`](scripts/acceptance.py)
  inspects the elaborated declaration, including implicit and instance binders. It permits
  natural-number parameters and numeric lower bounds, and rejects every other hypothesis and every
  nonstandard axiom. It does not test whether a definition expresses the intended model.
- **Independent check of the statement.** The main theorem has a comparator pair in
  [`PercolationAudit/`](PercolationAudit/). The `Challenge.lean` rebuilds the model from mathlib
  alone and states the theorem; the `Solution.lean` proves it from the library.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two statements
  agree, that only the standard axioms are used, and replays the proof through an independent
  implementation of the Lean kernel. The finite inequalities have no comparator pair. See
  [`PercolationAudit/README.md`](PercolationAudit/README.md).
- **Continuous integration.** The **CI** workflow builds the library and the comparator pair,
  rejects any `declaration uses 'sorry'`, checks the axiom reports, and runs the structural checker
  and the exact finite checks. The **Comparator audit** workflow runs the comparator on the pair.
  [`VERIFICATION.md`](VERIFICATION.md) records the checks.

The library contains 226 Lean files with 99,024 lines (`KNConjectures`: 41 files, 14,389 lines;
`Hypergraph`: 185 files, 84,635 lines), built on mathlib and the bond-percolation library.

## Building

Install Git, Python 3 and [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain) and selects Lean **4.32.0**, and Lake fetches the dependencies.
Allow substantial disk space for mathlib and the bond development. Then:

```sh
git clone https://github.com/nitromannitol/percolation-after-anthropic.git
cd percolation-after-anthropic
bash scripts/bootstrap.sh
```

The bootstrap fetches the pinned upstream commit, which is on no branch of
`anthropics/formal-math` (its default branch no longer contains `percolation/`), downloads the
mathlib cache, and runs the Lake build. Later builds use

```sh
lake exe cache get          # prebuilt mathlib
lake build                  # the default targets KNConjectures and Hypergraph
lake build PercolationAudit # the comparator pair, not a default target
```

The bond-percolation library has no prebuilt cache, so the first build compiles it as well as the
library. `import KNConjectures` and `import Hypergraph` load the two parts of the development.
[`lakefile.toml`](lakefile.toml) requires only the bond-percolation library; mathlib and the other
packages are resolved through it and pinned in [`lake-manifest.json`](lake-manifest.json):

| Package | Revision |
| --- | --- |
| `PercolationContinuity` ([`anthropics/formal-math`](https://github.com/anthropics/formal-math), subdirectory `percolation`) | `795efb86f191735c5481675763537cfb4ff37e55` |
| `mathlib` | `81a5d257c8e410db227a6665ed08f64fea08e997` |
| `plausible` | `e12c1910fe855cbfc38803cd4e55543906d5fa62` |
| `LeanSearchClient` | `c5d5b8fe6e5158def25cd28eb94e4141ad97c843` |
| `importGraph` | `7e9612bf0b9ee66db3cb5b9988a35afc706f5a12` |
| `proofwidgets` | `6e311e2a844da9b2cc3971187df2fe0066947b93` |
| `aesop` | `a7dbf0c63b694e47f425f3dcddbc0e178bb432d3` |
| `Qq` | `38d591e778f100aec9762bb582f9c7f55f50e9dc` |
| `batteries` | `023ce7d62a0531e22a5331e20b587817a80d49ff` |
| `Cli` | `88679d088c9720c27ebdf2ba4dafe17341747f94` |

The checks recorded in [`VERIFICATION.md`](VERIFICATION.md) are reproduced by

```sh
lake env lean scripts/Audit.lean
python3 scripts/acceptance.py . \
  Hypergraph.FinalCriticality:KNAll.Site.site_no_percolation_at_critical \
  Hypergraph.FinalCriticality:KNAll.Site.site_no_percolation_at_critical_primitive
python3 -m unittest discover -s tests -v
python3 tests/exact_hypergraph_checks.py
python3 Hypergraph/boolean-tutte/verify.py
```

`tests/test_acceptance.py` is the regression suite of the structural checker. The last two
commands are exact finite enumerations, extra checks and not proofs of the general results.
Selected output is in [`verification/`](verification/).

## Running the comparator

The configuration
[`PercolationAudit/SiteCriticality/comparator.json`](PercolationAudit/SiteCriticality/comparator.json)
permits exactly `propext`, `Classical.choice` and `Quot.sound` and enables the nanoda kernel. From
the repository root:

```sh
bash PercolationAudit/check_standalone.sh PercolationAudit/SiteCriticality/Challenge.lean
bash PercolationAudit/check_standalone.sh --vocabulary   # Challenge vs SolutionBasic
lake build PercolationAudit
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  lake env <comparator>/.lake/build/bin/comparator PercolationAudit/SiteCriticality/comparator.json
```

The first command should finish with `rc=0` and exactly one `declaration uses 'sorry'` warning, and
the comparator with `Your solution is okay!`. The tools are built at the pins
`leanprover/comparator` commit `575674928e239f5bc452aab72d1dd7b0f1326494`, `lean4export` at the
tag of the toolchain (`v4.32.0`), nanoda at `6ae1f0cd962f081f6c423454c5da729d841236a7` and landrun
at `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4`. See [`CONTRIBUTING.md`](CONTRIBUTING.md) for build
conventions.

## Repository layout

```text
KNConjectures/        the finite bond results; Statements*.lean state the conjectures and questions
Hypergraph/           the hyperedge inequality, site percolation and the main theorem
                      (FinalCriticality.lean)
Hypergraph/boolean-tutte/
                      a manuscript on an exact finite linear program and its regression (verify.py);
                      separate from the main theorem and not part of the Lean development
PercolationAudit/     the Mathlib-only comparator pair for the main theorem
docs/                 the manuscript, kn-results.tex and kn-results.pdf
scripts/              bootstrap.sh, Audit.lean, acceptance.py
tests/                test_acceptance.py, exact_hypergraph_checks.py
verification/         selected output of the verification commands
source-layout.json    maps the module names of the manuscript (KN.*) to the paths here
VERIFICATION.md       the review and the reproducible checks
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI
(GPT), under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel. The
models, tooling, cost and review status are disclosed in [`formalization.yaml`](formalization.yaml),
following the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Authors and citation

The Lean development in this repository is by **Ahmed Bou-Rabee**. It builds on Anthropic's separate bond-percolation proof as a pinned dependency; the authorship of that upstream work is distinct from the authorship of this repository. To cite this development, use [`CITATION.cff`](CITATION.cff). The conjectures and questions are those of [Kozma and Nitzan, *A reduction of the θ(p_c)=0 problem to a conjectured inequality*, arXiv:2401.12397](https://arxiv.org/abs/2401.12397). Built on Lean 4, mathlib and Lake; thanks to the Anthropic formal-math team for the upstream library.

## License

The Lean development is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE). The
upstream attribution of the bond-percolation dependency is in [`NOTICE`](NOTICE).
