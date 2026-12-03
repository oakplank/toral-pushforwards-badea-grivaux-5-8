# Generic failure of Haar convergence for toral pushforwards

**Jacob Branch** · Research preprint · 2 December 2026

[Read the eight-page paper](paper.pdf) · [Editable LaTeX source](paper.tex) · [Original question, p. 29](https://arxiv.org/pdf/2303.01089#page=29)

**Question 5.8 of Badea and Grivaux has an affirmative answer.** Fix any two integer matrices $A,B$ of the same dimension $d\ge2$ with nonzero determinants. In the full space of $A$-invariant probability measures on the torus, a residual set consists of atomless measures $\mu$ for which the individual images $(B^n)_*\mu$ fail to converge weakly to uniform measure. Residual means the set contains a countable intersection of dense open sets in the weak topology. The statement includes noncommuting matrices, common determinant primes and nontrivial Jordan blocks at eigenvalues of modulus one.

## What forces failure of convergence?

A power of $B$ fixes every point on a rational grid whose denominator is coprime to $\det B$. Such grids need not approximate an entire invariant measure. The proof identifies a subtorus on which they give the needed approximation. A bound on visits near zero forces a positive amount of mass onto this subtorus in a smaller open set of measures. For arbitrarily late times, this much mass returns to a small ball. One weak neighborhood separates those images from Haar measure.

Section 6 gives two atomless measures for the same four-dimensional pair. Uniform length on a coordinate circle approaches Haar under the powers of $B$, even though each image is supported on a line. A second law on the same circle misses a fixed interval in its first coordinate at every time. The examples explain why the proof tests the images against a fixed continuous function or a fixed weak neighborhood. [Exact examples](examples/README.md)

## Earlier work

Badea and Grivaux proved the result under a diagonalizability and spectral assumption on $A$, together with a coprimality or triangularity assumption. Boyle and Lind described a Fourier-free proof in the classical circle case and proposed using Yaari's periodic approximations to extend it. Yaari's theorems already supply the needed approximation when $B$ is unimodular, or, after a reduction, when the root-of-unity part of $A$ has finite order. Section 7 gives the deductions and cites Marcus and Yu–Gan. [Badea–Grivaux, Theorem 1.8](https://arxiv.org/pdf/2303.01089#page=7) · [Boyle–Lind seminar abstract](https://www.math.ubc.ca/node/4139) · [Yaari](https://doi.org/10.1017/etds.2026.10388)

## Scope of the Lean supplement

The full theorem has a **written proof** in Sections 2–5. Lean checks the following parts.

| File | Checked content |
| --- | --- |
| [ToralKernel.lean](ToralKernel.lean) and [ToralDeterminant.lean](ToralDeterminant.lean) | Finite-group orbit sums and the determinant progression, including singular reductions |
| [ToralRounding.lean](ToralRounding.lean) | Rounding identity in an integral lattice basis |
| [NeutralVisits.lean](NeutralVisits.lean) | Separation of circle visits and a stationary bound for nilpotent torus coordinates |
| [BG58Residual.lean](BG58Residual.lean) | The full question as a proposition, invariant restrictions, simultaneous return of a grid, weak closure of the tests, and two conditional category theorems |

The strongest formal theorem, `BG58.answer_of_grid_patches`, assumes local approximation by measures with enough mass on a returning grid and density of measures with uniformly small atoms. It concludes residual atomlessness and failure of Haar convergence. The construction of the subtorus, the spectral estimates, the approximation on a finite cover and the small-atom constructions are supplied in the paper. `BG58.Question58` names the universal statement.

## Reproduce the checks

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. Run these commands from the repository root. The Lake manifest locks mathlib and its dependencies. The toolchain is Lean 4.33.1. [Dependency revisions](lake-manifest.json)

```sh
python verify.py --fetch-cache
lake env python verify.py
python examples/line_measures.py
python examples/jordan_subsequence.py
python examples/salem_rounding.py
```

The verifier compiles the five local modules in a fresh directory, checks the axioms printed for 15 named declarations, and uses the pinned Lean kernel to replay each module against its compiled imports. It trusts the installed toolchain and the compiled dependencies. A standard Lake build is also available with `lake --wfail build`.

To typeset the paper, run `tectonic paper.tex`. Two builds produced identical PDF bytes with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1796256000`. Its SHA-256 is `ded92b22bdf75f7350ab2dfc890ac0f01c80fa4ee4c039b1eb4d945e4124c449`. [Tectonic](https://tectonic-typesetting.github.io/)

## Contributions and status

Jacob Branch directed the project. OpenAI Codex developed and wrote the argument, checked the source statements, prepared the Lean and Python supplements, and performed a separate review of the proof. This GitHub preprint has not undergone journal peer review. Historical priority is undetermined. [Jacob Branch on GitHub](https://github.com/oakplank)
