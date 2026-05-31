# lee-yang — Implementation Plan

*2026-05-31. Initial scoping. Subject to revision as the file structure
firms up against actual Mathlib API.*

**Revised 2026-05-31 post deep-think vet of the discharge architecture.**
Three recalibrations relative to the original scoping:

1. **`IsLeeYang` is fundamentally multivariate.** The pphi2 application
   takes a linear functional `S = ⟨ω, f⟩` on a joint measure; we need
   the joint to be Lee-Yang and a projection lemma to get the
   univariate Newman MGF on the marginal `S`. Univariate-only would
   force the pphi2 adapter into multivariate scaffolding.
2. **`iteratedAsano` is over arbitrary finite simple graphs with
   edge weights**, not specialized to the rectangular lattice.
   Keeps lee-yang clean of pphi2 grid topology; the proof is also
   cleaner (induction on the edge set).
3. **`evenPolynomialWick` takes an explicit variance parameter.**
   Pphi2 uses the Glimm–Jaffe `(a²)⁻¹` Wick normalization rather
   than unit variance; hardcoding a standard-normal baseline would
   shove a brutal scaling transformation into the adapter. Cheap
   design change, huge downstream payoff.

The original three-file structure stands; the recalibrations refine
the API of each file. Line estimates adjusted below.

## Goals

Provide the **foundational layer** of the Lee-Yang program, sufficient
for:

1. **Newman MGF Gaussian-domination** — the input needed by pphi2's
   discharge of `asymInteracting_expMoment_volume_uniform` Layer A.
2. A standalone Mathlib-quality Lee-Yang polynomial class API,
   suitable for downstream Gibbs / stat-mech / combinatorics work.

Out of scope for the **initial release**:

* Borcea-Brändén multivariate real-stable theory (would be a Phase 2).
* Kadison-Singer / interlacing-families machinery (Phase 3+).
* Lorentzian polynomials, matroid applications (Phase 3+).
* Hurwitz polynomial / control-theory connections (separate).

## File structure

```
LeeYang.lean                          -- root, re-exports public API

LeeYang/Polynomial/
  RealZeros.lean                      -- the Lee-Yang polynomial class
  Asano.lean                          -- Asano contractions
  HeilmannLieb.lean                   -- (optional, Phase 1.5) matching polynomial L-Y

LeeYang/Measure/
  Newman.lean                         -- Newman MGF Gaussian-domination
  GriffithsSimon.lean                 -- Ising → continuous-spin Lee-Yang
```

The split between `Polynomial/` and `Measure/` mirrors Mathlib's own
top-level structure and the natural division of the content (algebraic
zero-region results vs. probabilistic measure / MGF results).

## Phase 1 — minimum viable foundation (target ~1500-2500 lines)

### `LeeYang/Polynomial/RealZeros.lean` (~400-700 lines)

The polynomial-class definitions and basic closure properties.
**Lead with `NewmanClass`** (zeros on the imaginary axis) since that is
what `Measure/Newman.lean` and the pphi2 application consume; derive
the Lee-Yang circle view via Cayley transform as a downstream lemma,
not as the primary definition. This minimizes the Möbius / rational-
function bookkeeping (cited by the vet as a Mathlib-bordering risk).

* `Polynomial.NewmanClass` — primary: polynomials with zeros only on
  the imaginary axis (equivalently: in the closed left half-plane
  after the real-Newman ↔ complex-Newman bridge).
* `Polynomial.LeeYangCircle` — polynomials over `ℂ` with all zeros on
  `{|z| = 1}` (original Lee-Yang shape); defined as a derived view
  via Cayley.
* `Polynomial.RealZeros` — polynomials over `ℝ` with all zeros real
  (the bridge from Newman class via `iy → x`).
* Closure under: scaling, reciprocal, **multiplication**, complex
  conjugation, derivative (where applicable).
* Connection lemmas: Hurwitz ↔ Newman ↔ Lee-Yang via Cayley / Möbius
  transforms — built **only where needed**.
* If Mathlib has `Polynomial.Hurwitz` material, cite + extend; if not,
  define here and PR upstream later.

### `LeeYang/Polynomial/Asano.lean` (~400-800 lines)

Asano contractions and the closure theorem. **`iteratedAsano` lives at
the level of arbitrary finite simple graphs with edge weights** (per
deep-think vet — proof is by induction on the edge set; the rectangular-
lattice topology with periodic boundary conditions falls out as a trivial
instance and does *not* require cycle-by-cycle bookkeeping). Specializing
to the rectangular grid in this repo would pollute a general-purpose
library with pphi2 topology.

* `Polynomial.asanoContract` — the operation `D + (A+B+C)t` on a
  bilinear `Aw + Bz + Cwz + D`. Multivariate generalization.
* `Polynomial.asanoContract_preserves_zeroRegion` — Asano's main
  lemma: contraction of a polynomial with zeros outside a polydisk
  has zeros outside the corresponding region.
* `Polynomial.iteratedAsano` over `SimpleGraph V` with edge-weighting
  `V → V → ℝ` (ferromagnetic — non-negative coupling) — gives the
  Lee-Yang theorem for products of Newman-class single-site factors
  on an arbitrary graph. **No specialization to specific lattices.**
* `Polynomial.iteratedAsano_no_pbc_obstruction` (optional documentation
  lemma) — note that periodic boundary conditions / cycles in the
  graph don't affect the conclusion: Asano operates edge-by-edge and
  the zero-free regions are preserved regardless of cycle structure.

### `LeeYang/Measure/Newman.lean` (~400-700 lines, bumped from 300-500)

Newman's MGF Gaussian-domination — **the pphi2 Layer A input**.
**Define `IsLeeYang` directly for multivariate measures** (per
deep-think vet), with a projection lemma that drops to univariate
marginals along positive linear functionals.

* `MeasureTheory.Measure.IsLeeYang μ` — for `μ` a real Borel measure
  on a finite-dimensional `ℝ`-vector space `V` (or any product space
  with a "characteristic function on `V*`" — TBD on exact form): the
  multivariate characteristic function `t ↦ ∫ e^{i⟨t, x⟩} dμ(x)`
  extends to an entire function on `V* ⊗ ℂ` whose only zeros lie on
  the (purely imaginary) Newman locus.
* `MeasureTheory.Measure.IsLeeYang.projection` — **projection lemma**:
  if `μ` on `V` is Lee-Yang and `f : V → ℝ` is a linear functional
  with positive (or real, for even measures) coefficients in a fixed
  basis, then the pushforward `μ.map f` on `ℝ` is in the univariate
  Newman class. This is the bridge from joint Lee-Yang to univariate
  Newman MGF bound for `S = ⟨ω, f⟩`.
* `MeasureTheory.Measure.IsLeeYang.mgf_le_gaussian` — **univariate
  Newman's inequality** (1975, Thm 3): for `μ` on `ℝ` Lee-Yang and
  any `t ∈ ℝ`, `∫ e^{tx} dμ(x) ≤ exp(t² · Var(μ) / 2)`.
* `MeasureTheory.Measure.IsLeeYang.mgf_abs_le` — the `K = 2` variant:
  `∫ e^{|x|} dμ ≤ 2 · exp(Var(μ) / 2)`.
* Closure of `IsLeeYang` (multivariate) under:
  - **Independent product** (Hadamard factorization — characteristic
    functions multiply, zeros remain on Newman locus).
  - Scaling, translation (with variance adjustment).
* Combined consumer: `IsLeeYang μ` (multivariate) + `projection f` ⟹
  `mgf_abs_le` applied to the pushforward ⟹ `∫ e^{|⟨ω, f⟩|} dμ ≤
  2 · exp(Var_μ(⟨ω, f⟩) / 2)`. **This is exactly what pphi2 Layer A
  consumes.**

### `LeeYang/Measure/GriffithsSimon.lean` (~400-500 lines)

The bridge from combinatorial Ising Lee-Yang to continuous-spin
Lee-Yang. **`evenPolynomialWick` takes an explicit variance parameter
`c`** (per deep-think vet — pphi2 uses the Glimm-Jaffe `(a²)⁻¹` Wick
normalization, not a unit-variance baseline; hardcoding standard-normal
variance would shove a tedious scaling into the adapter).

* `MeasureTheory.Measure.evenPolynomialWick c a P` — for an even-degree
  monic polynomial `P : ℝ → ℝ`, a Wick-constant `c > 0`, and `a > 0`,
  the measure `dν_{c, a, P}(φ) = Z⁻¹ exp(-a² :P(φ):_c) dφ` where
  `:P(φ):_c` is the Wick-ordered polynomial at variance `c`. The `c`
  parameter is the *site variance* the Wick ordering subtracts; it
  matches the pphi2 `wickConstantAsym Nt Ns a mass` directly.
* `MeasureTheory.Measure.evenPolynomialWick_isLeeYang` — **the main
  theorem**: for even monic `P` with positive leading coefficient,
  `ν_{c, a, P}` has Lee-Yang characteristic function (in the
  multivariate-on-one-coordinate sense — trivially also univariate
  Newman after projection).
* Proof strategy: Griffiths-Simon approximation. Approximate
  `ν_{c, a, P}` in distribution by Asano-rescaled binary measures
  (Ising spin measures with shrinking spin variance, parameterized
  to match `c`); each binary approximant is manifestly Lee-Yang
  (single-site Ising = `(1+e^{2βh})e^{-βh}` in `h`, in the Newman
  class trivially); pass to the limit using Hurwitz's theorem (zero
  locations are stable under uniform convergence on compacta of
  entire functions). **Risk flagged by vet**: Mathlib's Hurwitz-theorem
  API state needs a recon pass before starting this file.
* References: Simon §VIII; Griffiths (1969); Sylvester (1976);
  Glimm-Jaffe Ch. 4.

## Phase 1.5 (optional) — `LeeYang/Polynomial/HeilmannLieb.lean`

The matching polynomial of a finite graph is in the Newman class.
Standalone application of the Asano machinery; nice demo of the
framework; useful for combinatorics downstream. **~300-500 lines**.

Skip in initial release if Layer A doesn't need it (it doesn't; the
pphi2 use case goes directly through Griffiths-Simon).

## Adoption plan

Once Phase 1 lands and the import surface is stable:

1. Bump pphi2 to require `lee-yang`. Wire `Measure.IsLeeYang` to the
   asym Wick measure via a thin instance (e.g.,
   `asym_wick_measure_isLeeYang` from `Measure.evenPolynomialWick_isLeeYang`).
2. Discharge the Layer A axiom in pphi2 using the imported
   `Measure.IsLeeYang.mgf_le_gaussian`.
3. Open issues / draft adoption for gibbs-variational and lgt as their
   maintainers want.

## Phase-1 total scope (revised post-vet)

| File | Lines |
|---|---|
| `Polynomial/RealZeros.lean` | 400-700 |
| `Polynomial/Asano.lean` | 400-800 |
| `Measure/Newman.lean` | **400-700** (was 300-500; multivariate IsLeeYang + projection lemma) |
| `Measure/GriffithsSimon.lean` | 400-500 |
| **Subtotal** | **~1600-2700** (was ~1500-2500) |
| (Optional `HeilmannLieb.lean`) | (300-500) |

Wall-clock estimate (per the project's calibrated formalization
heuristic): **~3-5 weeks** for Phase 1 if owned by one person familiar
with the math; faster as a focused workstream.

## Risks / unknowns (refined post-vet)

* **Mathlib coverage check**: does Mathlib already have Hurwitz
  polynomials? Lee-Yang? Newman? — needs an explicit search before
  starting `RealZeros.lean` to avoid duplication. Best guess:
  Mathlib has `Polynomial` and `Complex.Polynomial` infrastructure
  but nothing named `LeeYang` or `Newman` or `RealStable`.
* **Hurwitz uniform convergence for entire functions** (flagged HIGH
  by deep-think vet): the Griffiths-Simon proof needs Hurwitz's
  theorem in the right form (locally uniform convergence of analytic
  functions ⟹ zero localization). Mathlib's `AnalyticOn` /
  `tendstoLocallyUniformlyOn` infrastructure should cover this; the
  exact entire-function-on-`ℂ` API form may need adapter lemmas.
  **Action**: do a recon pass on Mathlib's Hurwitz/zero-tracking
  state before opening `GriffithsSimon.lean`; if adapters are
  substantial, add them as a sub-deliverable here rather than
  blocking on Mathlib changes.
* **Wick ordering on `ℝ` with explicit variance parameter**:
  `:P(φ):_c` for a single real variable at variance `c` is a
  ~10-line definition (Hermite-coefficient expansion). The pphi2 /
  gaussian-field Wick machinery is more general (multivariate,
  multi-measure); we want the bespoke single-site definition here
  with `c` as explicit parameter, then prove the interop lemma
  `evenPolynomialWick c = pphi2.wickConstantAsym-shape` in the
  pphi2 adapter.
* **Cayley-Möbius transforms** (flagged by vet): Mathlib's polynomial
  zero-tracking under rational maps may need bespoke algebraic
  scaffolding. Mitigation: lead with `NewmanClass` (zeros on
  imaginary axis) as the primary definition; the Lee-Yang circle
  view is derived only where it adds value, minimizing the Möbius
  bookkeeping. This is reflected in the file structure above.

## Initial milestone (if approved)

1. Verify Mathlib coverage — issue a recon report.
2. Run `lake update` to fetch Mathlib and confirm the toolchain builds.
3. Stub `LeeYang/Polynomial/RealZeros.lean` with definitions + signatures
   only; verify it type-checks.
4. Fill in the Lee-Yang multiplication closure as a smoke-test of the
   framework (it's the simplest non-trivial closure result).
5. Decision point: continue, adjust scope, or rethink.
