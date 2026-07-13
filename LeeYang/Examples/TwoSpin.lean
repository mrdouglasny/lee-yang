/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael R. Douglas
-/

import LeeYang.Measure.IsingLeeYang
import Mathlib.Tactic.Linarith

/-!
# One-spin and two-spin Ising examples

The examples pin the fugacity convention used in
`LeeYang.Measure.IsingLeeYang`: a spin contributes `1` in the minus state
and `z_x` in the plus state.  Thus the one-spin factor is `1 + z`, and
the two-spin edge factor with coupling `J` is

`e^J z_u z_v + e^{-J} z_u + e^{-J} z_v + e^J`.

The last lemma records the Taylor-coefficient obstruction behind the
mixed-sign two-spin counterexample `M(t) = 1 - p + p cosh(2t)`: for
`0 < p < 1/3`, the `t^4` coefficient is larger than the Gaussian with
the same variance, so unrestricted signed weights cannot satisfy the
Newman Gaussian-domination conclusion.
-/

open scoped BigOperators

namespace LeeYang

namespace Ising

/-- The one-spin factor in the `1 + z` fugacity normalization. -/
example : isingSingleSite (σ := Unit) () = 1 + MvPolynomial.X () := rfl

/-- The two-spin factor in the `1 + z` fugacity normalization. -/
example (J : ℝ) :
    isingEdgeFactor (σ := Bool) false true J =
      MvPolynomial.C ((Real.exp J : ℝ) : ℂ) * MvPolynomial.X false * MvPolynomial.X true +
        MvPolynomial.C ((Real.exp (-J) : ℝ) : ℂ) * MvPolynomial.X false +
        MvPolynomial.C ((Real.exp (-J) : ℝ) : ℂ) * MvPolynomial.X true +
        MvPolynomial.C ((Real.exp J : ℝ) : ℂ) := rfl

/-- The mixed-sign two-spin MGF flagged by the pphi2 Layer-A scoping note. -/
noncomputable def mixedSignTwoSpinMgf (p t : ℝ) : ℝ :=
  1 - p + p * Real.cosh (2 * t)

/-- For `0 < p < 1/3`, the `t^4` coefficient of
`1 - p + p cosh(2t)` is larger than the same-variance Gaussian
coefficient. -/
lemma mixedSign_twoSpin_taylor_obstruction {p : ℝ} (hp0 : 0 < p)
    (hp : p < (1 / 3 : ℝ)) :
    2 * p ^ 2 < (2 / 3) * p := by
  nlinarith

end Ising

end LeeYang
