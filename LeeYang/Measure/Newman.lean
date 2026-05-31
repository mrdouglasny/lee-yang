/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Newman's MGF Gaussian-domination

For a real Borel measure `μ` on `ℝ` whose characteristic function
extends to an entire function in the Newman class (all zeros on the
imaginary axis), the moment generating function is **dominated by
the Gaussian MGF with the same variance**:

  `∫ e^{tx} dμ(x) ≤ exp(t² · Var(μ) / 2)`,

with the corresponding `|·|`-form

  `∫ e^{|x|} dμ(x) ≤ 2 · exp(Var(μ) / 2)`.

This is Newman (1975) Theorem 3. It is the core analytic bridge
between the **combinatorial** Lee-Yang theorem (zero-region structure
of partition functions) and **probabilistic** concentration bounds.

The pphi2 cylinder construction consumes this directly as Layer A of
the `asymInteracting_expMoment_volume_uniform` discharge.

## Main definitions (planned)

**`IsLeeYang` is fundamentally multivariate** (per deep-think vet —
the pphi2 application takes a linear functional `S = ⟨ω, f⟩` on a
joint measure; univariate-only would force a multivariate scaffold
in the adapter).

* `MeasureTheory.Measure.IsLeeYang μ` — for `μ` a real Borel measure
  on a finite-dimensional `ℝ`-vector space `V`: the multivariate
  characteristic function `t ↦ ∫ e^{i⟨t, x⟩} dμ(x)` extends to an
  entire function on `V* ⊗ ℂ` whose zeros lie on the (purely
  imaginary) Newman locus.
* (Closure under independent product, scaling, translation as
  explicit lemmas — Hadamard factorization for product.)

## Main theorems (planned)

* `MeasureTheory.Measure.IsLeeYang.projection` — **projection lemma**:
  if `μ` on `V` is Lee-Yang and `f : V →ₗ[ℝ] ℝ` is a linear functional
  (with the appropriate positivity / evenness condition), the
  pushforward `μ.map f` on `ℝ` is in the univariate Newman class.
  **This is the bridge** from multivariate joint Lee-Yang to the
  univariate Newman MGF for `S = ⟨ω, f⟩`.
* `MeasureTheory.Measure.IsLeeYang.mgf_le_gaussian` — Newman's
  univariate inequality (1975, Thm 3) for the projected marginal:
  `∫ e^{tx} dμ_marg(x) ≤ exp(t² · Var(μ_marg) / 2)`.
* `MeasureTheory.Measure.IsLeeYang.mgf_abs_le` — the `K = 2` variant:
  `∫ e^{|x|} dμ_marg ≤ 2 · exp(Var(μ_marg) / 2)`.
* `MeasureTheory.Measure.IsLeeYang.product` — independent product
  preserves the class (Hadamard factorization).
* **Composed consumer for pphi2 Layer A**:
  `IsLeeYang μ` (multivariate joint) + `projection f` (Newman class
  on the marginal) + `mgf_abs_le` ⟹
  `∫ e^{|⟨ω, f⟩|} dμ ≤ 2 · exp(Var_μ(⟨ω, f⟩) / 2)`.

## References

* C. M. Newman, *Inequalities for Ising models and field theories
  which obey the Lee-Yang theorem*, Comm. Math. Phys. 41 (1975), 1–9.

## Status

**Stub.**
-/

import LeeYang.Polynomial.RealZeros
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace MeasureTheory.Measure

-- (definitions to be added)

end MeasureTheory.Measure
