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

### `LeeYang/Polynomial/RealZeros.lean` — **DONE** (293 lines, 0 sorries, 0 axioms)

The polynomial-class definitions and basic closure properties. Lead
with `NewmanClass` (zeros on the imaginary axis), since that is what
`Measure/Newman.lean` and the pphi2 application consume.

**Landed:**

* `Polynomial.NewmanClass` — univariate, zeros on the imaginary axis.
  Closures: `mul`, `const_mul`, `map_starRingEnd`. Equivalent formulation
  `iff_roots` over the `roots` multiset.
* `Polynomial.RealZeros` — `ℝ[X]` analogue; nonzero with every complex
  root real after complexification. Closures: `mul`, `const_mul`.
* `Polynomial.LeeYangCircle` — `ℂ[X]` view: zeros on the unit circle.
  Stated as a thin predicate; the Cayley-Möbius bridge to `NewmanClass`
  is deferred (not on any current critical path).
* `MvPolynomial.IsPolydiskZeroFree` — multivariate analogue: nonzero
  with no zero on the open unit polydisk. Closures: `mul`, `const_mul`,
  `rename` (under injective relabelings).

**Deferred:**

* Cayley-Möbius bridge `NewmanClass ↔ LeeYangCircle` — needed only if
  a downstream consumer wants to work in the unit-circle picture.
* Reciprocal and derivative closures — defer until a consumer asks.

### `LeeYang/Polynomial/Asano.lean` — **DONE** (749 lines, 0 sorries, 0 axioms)

Asano contractions and the closure theorem, plus a list-based iterator.
The graph-theoretic `SimpleGraph` framing in the original plan was
replaced by a simpler **list-of-edges** fold (with the graph version
recoverable as `G.edgeFinset.toList`); this avoids dependent-type
bookkeeping while exposing the same mathematical content.

**Landed:**

* `Polynomial.Bilinear R` — structure for `A·zw + B·z + C·w + D` with
  `eval`, `IsSymmetric`, `eval_symm`.
* `Polynomial.asanoContract : Bilinear R → R[X]` — `C A · X + C D`;
  `asanoContract_eval` computes `A · t + D`.
* `polydisk_surj_mul_of_disk_lt_one` — analytic sub-lemma: any
  `c : ℂ` with `‖c‖ < 1` is `z · w` with `‖z‖, ‖w‖ < 1`.
* Pre-cases: `asanoContract_no_zero_of_polydisk_no_zero_A_zero`,
  `asanoContract_no_zero_of_polydisk_no_zero_bilinearOnly`.
* `asanoK`, `asanoOptimalPhase` (+ `_norm`, `_realign`),
  `asanoQuadratic`, with steps 3-7 lemmas
  (`asanoQuadratic_eq_norm_sq_diff`, `asanoQuadratic_nonneg_of_lt_one`,
  `asanoQuadratic_nonneg_at_one`, `asanoK_abs_norm_mul_sub_le`,
  `norm_A_le_norm_D_of_polydisk_no_zero`).
* **Master Asano theorem** `asanoContract_no_zero_of_polydisk_no_zero`
  — polydisk-zero-free `Bilinear ℂ` ⟹ disk-zero-free univariate
  contraction.
* `MvPolynomial.embedUnivariate` — lift `(MvPolynomial σ ℂ)[X]` into
  `MvPolynomial (σ ⊕ Unit) ℂ`.
* `MvPolynomial.applySingleAsanoContract` + preservation theorem —
  single-edge step at the type-growing index set `σ ⊕ Unit`.
* `MvPolynomial.asanoContractInPlace u b` + preservation theorem —
  in-place variant at fixed index set `σ`, with the fresh slot renamed
  to a designated vertex `u : σ`.
* `MvPolynomial.iteratedAsano steps` — pure foldr product over a list
  of `(vertex, bilinear)` steps; stays at fixed `σ`.
* `MvPolynomial.iteratedAsano_isPolydiskZeroFree` — induction on the
  list using `IsPolydiskZeroFree.mul`.

**Deferred:**

* `SimpleGraph V` packaging (`iteratedAsano_for_graph` corollary using
  `G.edgeFinset.toList`) — straightforward wrapper; defer until a
  consumer needs it.
* Type-growing `iteratedAsano` over `σ ⊕ Unit^k` — kept as an
  alternative formulation noted in the file docstring; the in-place
  version is sufficient for current consumers.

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

## Phase-1 total scope (revised post-vet, with actuals)

| File | Estimated | Actual | Status |
|---|---|---|---|
| `Polynomial/RealZeros.lean` | 400-700 | **293** | DONE 2026-06-02 |
| `Polynomial/Asano.lean` | 400-800 | **749** | DONE 2026-06-02 |
| `Measure/Newman.lean` | 400-700 | — | not started |
| `Measure/GriffithsSimon.lean` | 400-500 | — | not started |
| **Subtotal so far** | — | **1042** | 2/4 files |
| (Optional `HeilmannLieb.lean`) | 300-500 | — | deferred |

Wall-clock so far: polynomial side (~2 files, 1042 lines, 8 commits)
landed in **2 days active** (2026-05-31 → 2026-06-02), well inside the
calibrated formalization heuristic. Remaining measure-side estimated
~1-2 weeks active.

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

---

## Phase 1-M REVISED (2026-07-12): inequality-first measure side

**Supersedes the `Measure/Newman.lean` + `Measure/GriffithsSimon.lean` designs above for the
pphi2 consumer.** Full rationale + double-vet record (Gemini 3.1-pro; Codex GPT-5.5):
`pphi2/planning/layer-a-lee-yang-scoping.md`. Headlines: (i) the pphi2 consumer is an
inequality at a FIXED finite lattice, so **Hadamard factorization and Hurwitz's theorem are
out of scope** — Newman's bound is proved at the finite-Ising/polynomial level and the
*inequality* (not zero structure) passes through the Griffiths–Simon limit; (ii) ⚠ the pphi2
target axiom was found **over-quantified** (Newman requires sitewise same-sign `f`; mixed
signs have a verified 2-spin counterexample) — all statements below carry `0 ≤ f` and the
signed case is recovered downstream by the `f₊/f₋` split.

### `Measure/NewmanPolynomial.lean` (new; replaces the measure-level `IsLeeYang` route)

Pinned statement shapes (constants vetted):

1. `newmanCoshFactor_le` — ∀ `x : ℝ`, `θ : ℝ`, `cos θ ≠ 1`:
   `(cosh x − cos θ)/(1 − cos θ) ≤ exp(x²/(2(1 − cos θ)))`.
   Proof: even-Taylor coefficient comparison; per coefficient it reduces to
   `(1−cos θ)^{n−1} ≤ (2n−1)!!`, which holds since `1−cos θ ≤ 2 ≤ (2n−1)!!^{1/(n−1)}`-wise
   (`2^{n−1} ≤ (2n−1)!!`). Fully elementary; no complex analysis.
2. `evenUnitCircleRoots_mgf_factorization` — for an even, finitely-supported random variable
   `S` with values in `(1/q)·ℤ`, `|S| ≤ D`, whose fugacity polynomial
   `Q(z) := Σ_s P(S=s)·z^{q(s+D)}` has all roots on the unit circle (the Lee–Yang input) and
   `Q` real, `Q(1) = 1` normalized: pairing conjugate roots `e^{±iθⱼ}`,
   `MGF_S(t) = ∏ⱼ (cosh(t/q) − cos θⱼ)/(1 − cos θⱼ)`, and
   `Var(S) = Σⱼ (1/q²)/(1 − cos θⱼ)` (from `M(0)=1, M'(0)=0` and log-additivity).
   (θⱼ = 0 excluded: `Q(1) = 1 > 0`.)
3. `newman_mgf_le_gaussian` — compose 1+2: `MGF_S(t) ≤ exp(t²·Var(S)/2)` for all `t`.
4. `newman_absMgf_le_two_exp` — evenness: `E e^{|S|} ≤ 2·MGF_S(1) ≤ 2·exp(Var(S)/2)`.

### `Measure/IsingLeeYang.lean` (new; the A1 bridge — feeds deliverable 2's hypothesis)

5. `isingPartition_isPolydiskZeroFree` — the multivariate field-variable partition function of
   a finite ferromagnetic Ising system (single-spin polynomial per site, `iteratedAsano` over
   the nonneg-weight edge list) is polydisk-zero-free. (The Polynomial/ engine is done; this
   is assembly.)
6. `diagonal_specialization_unitCircleRoots` — for integer weights `w_x ≥ 0` not all zero:
   the one-variable specialization `P(z) := Z(z^{w_x})` has (i) no zeros in `|z| < 1`
   (polydisk zero-freeness; `w_x = 0` sites give `z_x = 1`, which marginalizes to a smaller
   ferromagnetic subsystem — vetted boundary case), (ii) real coefficients and the reciprocal
   symmetry `z^{deg}·P(1/z) = P(z)` from evenness of the spin distribution, hence
   (iii) **all zeros on `|z| = 1`**. This is deliverable 2's hypothesis for `S = Σ w_x σ_x`.
7. Worked examples file (`examples/TwoSpin.lean`): one-spin (`cosh`), two-spin — pin the
   fugacity↔field conventions BEFORE the general lemma (the historical sign-error entry
   point), and include the mixed-sign 2-spin COUNTEREXAMPLE as a `#eval`/lemma documenting
   why `0 ≤ w` is required.

### `Measure/GriffithsSimon.lean` (unchanged scope, lighter target)

8. GS approximation of `evenPolynomialWick c a P` by Asano-rescaled Ising blocks INSIDE the
   full Gibbs measure (approximants = genuine finite Ising Gibbs measures), with:
   MGF and variance convergence via uniform sub-Gaussian control (the analytically careful
   step — Simon–Griffiths CMP 33 (1973); Simon *P(φ)₂* §VIII.3). NO Hurwitz, NO zero
   tracking: only `MGF_n(t) ≤ exp(t²Var_n/2)` passes to the limit.
9. Real (non-integer) weights by density: rational approximation of `f ≥ 0` at fixed lattice,
   continuity of both sides (one limit, elementary).

Consumer (pphi2 `AsymInteractingLeeYang.lean`, lives in pphi2): instantiate 5–8 for
`interactingLatticeMeasureAsym` (ferromagnetic nearest-neighbor from `−Δ_a` off-diagonal
signs; single-site Wick factor = `evenPolynomialWick (wickConstantAsym)`), delivering the
**sign-restricted** corrected axiom; the `f₊/f₋` split lemma also lives in pphi2 (Layer C).
