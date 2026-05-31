/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Griffiths-Simon approximation

Every continuous-spin **Lee-Yang measure** on `ℝ` of the form

  `dν_{a,P}(φ) = Z_{a,P}^{-1} exp(-a² :P(φ):) dφ`

(with `P` an even-degree monic polynomial with positive leading
coefficient, so the Wick-ordered density is positive in Simon's
sense) arises as a weak limit of Asano-rescaled Ising spin measures
(±1-valued, with shrinking spin variance).

Each Ising approximant is manifestly Lee-Yang (the single-site Ising
characteristic function is a polynomial in the fugacity whose only
zero lies on the imaginary axis). Passing to the limit via Hurwitz's
theorem (zero locations stable under locally uniform convergence on
compacta) gives the continuous-spin Lee-Yang property.

This is the bridge that lets `Measure/Newman.lean`'s MGF inequality
apply to the single-site Wick measure underlying continuous-spin
P(φ) field theories — i.e., it is the foundation of pphi2's
Layer A discharge.

## Main definitions (planned)

**`evenPolynomialWick` takes an explicit variance parameter `c`** (per
deep-think vet — pphi2 uses the Glimm-Jaffe `(a²)⁻¹` Wick normalization
rather than a unit-variance baseline; hardcoding standard-normal
variance would shove a brutal scaling transformation into the adapter).

* `MeasureTheory.Measure.evenPolynomialWick c a P` — for a Wick-constant
  `c > 0`, lattice spacing `a > 0`, and an even-monic polynomial
  `P : ℝ → ℝ`, the measure
  `dν_{c,a,P}(φ) = Z⁻¹ exp(-a² :P(φ):_c) dφ`, where `:P(φ):_c` is the
  Wick-ordered polynomial at variance `c`. The `c` parameter is the
  *site variance* the Wick ordering subtracts; it matches the pphi2
  `wickConstantAsym Nt Ns a mass` directly without rescaling.

## Main theorems (planned)

* `MeasureTheory.Measure.evenPolynomialWick_isLeeYang` — the main
  theorem: `evenPolynomialWick c a P` is in
  `MeasureTheory.Measure.IsLeeYang` (as a 1D measure, trivially
  multivariate-on-one-coordinate).
* (intermediate) `MeasureTheory.Measure.ising_approximant_isLeeYang` —
  each binary Asano-rescaled Ising measure (parameterized to match
  variance `c`) is Lee-Yang.
* (intermediate) `MeasureTheory.Measure.ising_approximant_weakConverges` —
  the Asano-rescaled Ising measures converge weakly to
  `evenPolynomialWick c a P`.
* (intermediate, **risk flagged**) `MeasureTheory.Measure.hurwitz_limit_isLeeYang` —
  weak convergence + each approximant in Lee-Yang ⟹ limit in Lee-Yang
  (via Hurwitz's theorem on entire functions). **Mathlib's Hurwitz API
  state needs a recon pass** before starting this file.

## References

* B. Simon, *The P(φ)₂ Euclidean (Quantum) Field Theory*, Princeton
  (1974), Ch. VIII.
* R. B. Griffiths, *Rigorous results for Ising ferromagnets of
  arbitrary spin*, J. Math. Phys. 10 (1969), 1559–1565.
* G. S. Sylvester, *Continuous-spin Ising ferromagnets*,
  Ann. Phys. 102 (1976), 88–105.
* J. Glimm and A. Jaffe, *Quantum Physics*, 2nd ed., Springer (1987),
  Ch. 4.

## Status

**Stub.**
-/

import LeeYang.Measure.Newman

namespace MeasureTheory.Measure

-- (definitions to be added)

end MeasureTheory.Measure
