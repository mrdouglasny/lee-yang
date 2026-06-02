# lee-yang

A Lean 4 / Mathlib formalization of the **Lee-Yang program** in
polynomial stability theory: real-zero / zero-region structure for
polynomials, Asano contractions, Newman's MGF Gaussian-domination, and
the Griffiths-Simon bridge from Ising to continuous spins.

Mathlib-only dependencies. Designed to be Mathlib-upstreamable: the
files here are deliberately scoped so that each could be lifted into
`Mathlib.Analysis.Polynomial.*` or `Mathlib.MeasureTheory.*` without
refactoring once the contributor capacity is there.

## What "Lee-Yang" means here

The original Lee-Yang theorem (1952) showed that the partition function
of the ferromagnetic Ising model has all its complex zeros on the unit
circle in the fugacity plane. Modern usage of "Lee-Yang" covers a
larger program:

* **Lee-Yang polynomials** — polynomials with zeros confined to a
  prescribed region (unit circle, real line, upper / lower half-plane).
* **Asano contractions** (Asano 1970; Ruelle 1971; Lieb-Sokal 1981) —
  an algebraic operation on multivariate polynomials that preserves
  zero-region structure under contraction of variables.
* **Newman class / Newman MGF inequality** (Newman 1974, 1975) —
  polynomials with real zeros (in fugacity terms: imaginary axis);
  the MGF of the corresponding random variable is dominated by a
  Gaussian MGF with the same variance.
* **Griffiths-Simon approximation** — every continuous-spin Lee-Yang
  measure on `ℝ` arises as a weak limit of (Asano-rescaled) Ising spin
  measures; the bridge that lets continuous-spin field theories
  inherit Lee-Yang.
* **Heilmann-Lieb** (1972) — matching polynomials of finite graphs are
  in Newman's class (real zeros).

The framework has broader modern applications beyond what is
formalized here, all of which would be natural downstream uses:

* Borcea-Brändén theory of **real-stable polynomials** (multivariate
  Lee-Yang), ~2009.
* Marcus-Spielman-Srivastava's solution of **Kadison-Singer** (2013),
  using interlacing families of real-stable polynomials.
* Anari-Liu-Oveis Gharan and others on **Lorentzian polynomials**,
  log-concavity, Mason's conjecture, matroid theory.
* Stability theory for ODEs (Hurwitz polynomials).

## Status

**Phase 1 polynomial side complete** (2026-06-02). The
`LeeYang/Polynomial/` directory is sorry-free and axiom-free; the
master Asano theorem and its multivariate iteration are landed and
ready to feed the measure-theoretic side.

| File | Lines | Contents |
|---|---|---|
| `Polynomial/RealZeros.lean` | 293 | `Polynomial.NewmanClass` (univariate, zeros on the imaginary axis) + closures `mul`, `const_mul`, `map_starRingEnd`; derived `Polynomial.RealZeros`, `Polynomial.LeeYangCircle`; `MvPolynomial.IsPolydiskZeroFree` + closures `mul`, `const_mul`, `rename` (under injective relabelings). |
| `Polynomial/Asano.lean` | 749 | `Polynomial.Bilinear` record, univariate `asanoContract`, polydisk-to-disk surjectivity sub-lemma, **master Asano theorem** `asanoContract_no_zero_of_polydisk_no_zero` (polydisk-zero-free ⟹ disk-zero-free for the contraction), `MvPolynomial.embedUnivariate` / `applySingleAsanoContract` / `asanoContractInPlace` (single-edge multivariate contractions, fixed-index variant), and `iteratedAsano` (foldr over a list of `(vertex, bilinear)` steps) with the preservation theorem `iteratedAsano_isPolydiskZeroFree`. |

**Counts**: 2 files, 1042 lines, **0 sorries, 0 axioms**.

**Next deliverables** (per [PLAN.md](PLAN.md)):

1. `Measure/Newman.lean` — `MeasureTheory.Measure.IsLeeYang` + projection
   lemma + Newman MGF Gaussian-domination inequality (**the pphi2
   Layer A consumer**; ~400-700 lines estimated).
2. `Measure/GriffithsSimon.lean` — Ising → continuous-spin Lee-Yang via
   Asano-rescaled binary approximation + Hurwitz's theorem
   (~400-500 lines).
3. (Optional Phase 1.5) `Polynomial/HeilmannLieb.lean` — matching
   polynomials of finite graphs are in Newman's class.

## Why a standalone repo

The Lee-Yang material is **mathematically generic** — it depends only
on Mathlib's polynomial / complex-analysis / measure-theory layer and
has clear consumers across several otherwise-unrelated formalization
projects:

| Downstream project | Existing relationship to `lee-yang` material |
|---|---|
| [`pphi2`](https://github.com/mrdouglasny/pphi2) | Constructive P(φ)₂ QFT — needs Newman MGF + Griffiths-Simon for the cylinder volume-uniform interacting exp-moment (`asymInteracting_expMoment_volume_uniform` discharge, Layer A) |
| [`gibbs-variational`](https://github.com/mrdouglasny/gibbs-variational) | Variational characterization of Gibbs measures — needs Lee-Yang for partition function zero structure |
| [`lgt`](https://github.com/mrdouglasny/lgt) | Lattice gauge theory — Ising-class partition functions, Lee-Yang for confinement / phase transitions |
| Future stat-mech / combinatorics work | Real-stable polynomials, matroid theory, log-concavity |

Putting this content in any one of those projects' `GeneralResults/`
directories would force a heavy upstream dependency on every other
consumer. A small, focused, Mathlib-only repo solves this cleanly.

## License

Apache 2.0. See `LICENSE` (TODO).

## References

* T. D. Lee and C. N. Yang, *Statistical theory of equations of state
  and phase transitions, II. Lattice gas and Ising model*,
  Phys. Rev. 87 (1952), 410–419.
* T. Asano, *Theorems on the partition functions of the Heisenberg
  ferromagnets*, J. Phys. Soc. Japan 29 (1970), 350–359.
* D. Ruelle, *Extension of the Lee-Yang circle theorem*,
  Phys. Rev. Lett. 26 (1971), 303–304.
* E. H. Lieb and A. Sokal, *A general Lee-Yang theorem for one-component
  and multicomponent ferromagnets*, Comm. Math. Phys. 80 (1981), 153–179.
* C. M. Newman, *Zeros of the partition function for generalized Ising
  systems*, Comm. Pure Appl. Math. 27 (1974), 143–159.
* C. M. Newman, *Inequalities for Ising models and field theories which
  obey the Lee-Yang theorem*, Comm. Math. Phys. 41 (1975), 1–9.
* R. B. Griffiths, *Rigorous results for Ising ferromagnets of arbitrary
  spin*, J. Math. Phys. 10 (1969), 1559–1565.
* B. Simon, *The P(φ)₂ Euclidean (Quantum) Field Theory*, Princeton
  (1974), Ch. V, VIII.
* J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point
  of View*, 2nd ed., Springer (1987), Ch. 4, 18, 19.
* J. Borcea and P. Brändén, *The Lee-Yang and Pólya-Schur programs.
  I. Linear operators preserving stability*, Invent. Math. 177 (2009),
  541–569.
* A. Marcus, D. Spielman, N. Srivastava, *Interlacing families II:
  Mixed characteristic polynomials and the Kadison-Singer problem*,
  Ann. of Math. 182 (2015), 327–350.
