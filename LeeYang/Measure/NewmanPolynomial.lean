/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael R. Douglas
-/

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newman polynomial MGF bounds

This file formalizes the elementary finite-product side of Newman's
Gaussian domination argument.  The root-pairing step from a palindromic
unit-circle polynomial is isolated as the structure
`PairedUnitCircleFactorization`: it records the paired factors
`e^{±i theta_k}` as input data.  From that bridge, the MGF and absolute-MGF
bounds are proved without axioms or placeholders.
-/

namespace MeasureTheory.Measure

open Finset
open scoped BigOperators
open scoped Polynomial

/-- The normalized cosh factor associated to the unit-circle pair
`e^{±i theta}`. -/
noncomputable def newmanCoshFactor (x theta : ℝ) : ℝ :=
  (Real.cosh x - Real.cos theta) / (1 - Real.cos theta)

private lemma one_sub_cos_pos_of_ne_one {theta : ℝ}
    (h : Real.cos theta ≠ 1) : 0 < 1 - Real.cos theta := by
  have hlt : Real.cos theta < 1 := lt_of_le_of_ne (Real.cos_le_one theta) h
  linarith

private lemma newmanCoshFactor_nonneg (x theta : ℝ) :
    0 ≤ newmanCoshFactor x theta := by
  by_cases htheta : Real.cos theta = 1
  · simp [newmanCoshFactor, htheta]
  · have hden : 0 ≤ 1 - Real.cos theta :=
      (one_sub_cos_pos_of_ne_one htheta).le
    have hnum : 0 ≤ Real.cosh x - Real.cos theta := by
      nlinarith [Real.one_le_cosh x, Real.cos_le_one theta]
    exact div_nonneg hnum hden

private lemma newmanCoshFactor_pos {x theta : ℝ}
    (htheta : Real.cos theta ≠ 1) : 0 < newmanCoshFactor x theta := by
  have hden : 0 < 1 - Real.cos theta := one_sub_cos_pos_of_ne_one htheta
  have hnum : 0 < Real.cosh x - Real.cos theta := by
    nlinarith [Real.one_le_cosh x, hden]
  exact div_pos hnum hden

private lemma cosh_sub_one_le_mul_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x - 1 ≤ x * Real.sinh x := by
  let F : ℝ → ℝ := fun y => y * Real.sinh y - (Real.cosh y - 1)
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · change ContinuousOn
        (fun y : ℝ => y * Real.sinh y - (Real.cosh y - 1)) (Set.Ici 0)
      fun_prop
    · change DifferentiableOn ℝ
        (fun y : ℝ => y * Real.sinh y - (Real.cosh y - 1)) (interior (Set.Ici 0))
      fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      have hderiv : deriv F y = y * Real.cosh y := by
        change deriv (fun y : ℝ => y * Real.sinh y - (Real.cosh y - 1)) y =
          y * Real.cosh y
        rw [deriv_fun_sub (by fun_prop) (by fun_prop)]
        rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
        simp [Real.deriv_sinh, Real.deriv_cosh]
      rw [hderiv]
      exact mul_nonneg (le_of_lt hy) (Real.cosh_pos y).le
  have h := hmono (a := 0) (b := x) (by simp) hx hx
  have hF0 : F 0 = 0 := by simp [F]
  have hFx : 0 ≤ F x := by simpa [hF0] using h
  simpa [F, sub_nonneg] using hFx

private lemma newman_log_deriv_numer_nonneg {a x : ℝ}
    (ha : -1 ≤ a) (hx : 0 ≤ x) :
    0 ≤ x * (Real.cosh x - a) - (1 - a) * Real.sinh x := by
  let G : ℝ → ℝ :=
    fun y => y * (Real.cosh y - a) - (1 - a) * Real.sinh y
  have hmono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · change ContinuousOn
        (fun y : ℝ => y * (Real.cosh y - a) - (1 - a) * Real.sinh y)
        (Set.Ici 0)
      fun_prop
    · change DifferentiableOn ℝ
        (fun y : ℝ => y * (Real.cosh y - a) - (1 - a) * Real.sinh y)
        (interior (Set.Ici 0))
      fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : 0 ≤ y := le_of_lt hy
      have hderiv :
          deriv G y = y * Real.sinh y + a * (Real.cosh y - 1) := by
        change
          deriv
            (fun y : ℝ => y * (Real.cosh y - a) - (1 - a) * Real.sinh y)
            y =
            y * Real.sinh y + a * (Real.cosh y - 1)
        rw [deriv_fun_sub (by fun_prop) (by fun_prop)]
        rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
        simp [Real.deriv_sinh, Real.deriv_cosh]
        ring
      rw [hderiv]
      have hsinh_nonneg : 0 ≤ Real.sinh y := by
        exact Real.sinh_nonneg_iff.mpr hy0
      have hmain : 0 ≤ y * Real.sinh y - (Real.cosh y - 1) := by
        exact sub_nonneg.mpr (cosh_sub_one_le_mul_sinh_of_nonneg hy0)
      have hcoshsub : 0 ≤ Real.cosh y - 1 := by
        nlinarith [Real.one_le_cosh y]
      by_cases ha0 : 0 ≤ a
      · exact add_nonneg (mul_nonneg hy0 hsinh_nonneg) (mul_nonneg ha0 hcoshsub)
      · have hmul : -(Real.cosh y - 1) ≤ a * (Real.cosh y - 1) := by
          simpa [neg_mul] using mul_le_mul_of_nonneg_right ha hcoshsub
        linarith
  have h := hmono (a := 0) (b := x) (by simp) hx hx
  simpa [G] using h

private lemma newmanCoshFactor_le_of_nonneg {a x : ℝ}
    (ha_low : -1 ≤ a) (ha_lt : a < 1) (hx : 0 ≤ x) :
    (Real.cosh x - a) / (1 - a) ≤
      Real.exp (x ^ 2 / (2 * (1 - a))) := by
  have hc_pos : 0 < 1 - a := by linarith
  let F : ℝ → ℝ :=
    fun y => Real.log ((Real.cosh y - a) / (1 - a)) -
      y ^ 2 / (2 * (1 - a))
  have hanti : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro y hy
      have harg_pos : 0 < (Real.cosh y - a) / (1 - a) := by
        have hnum : 0 < Real.cosh y - a := by
          nlinarith [Real.one_le_cosh y, ha_lt]
        exact div_pos hnum hc_pos
      change ContinuousWithinAt
        (fun y : ℝ => Real.log ((Real.cosh y - a) / (1 - a)) -
          y ^ 2 / (2 * (1 - a))) (Set.Ici 0) y
      have harg_ne : (Real.cosh y - a) / (1 - a) ≠ 0 := harg_pos.ne'
      have hu_cont : ContinuousWithinAt
          (fun y : ℝ => (Real.cosh y - a) / (1 - a)) (Set.Ici 0) y := by
        exact ((Real.continuous_cosh.continuousWithinAt.sub
          continuousWithinAt_const).div_const (1 - a))
      have hquad_cont : ContinuousWithinAt
          (fun y : ℝ => y ^ 2 / (2 * (1 - a))) (Set.Ici 0) y := by
        fun_prop
      have hlog_cont : ContinuousWithinAt
          (fun y : ℝ => Real.log ((Real.cosh y - a) / (1 - a))) (Set.Ici 0) y := by
        simpa [Function.comp_def] using
          (Real.continuousAt_log harg_ne).comp_continuousWithinAt
            (f := fun y : ℝ => (Real.cosh y - a) / (1 - a)) hu_cont
      exact hlog_cont.sub hquad_cont
    · intro y hy
      rw [interior_Ici] at hy
      have harg_pos : 0 < (Real.cosh y - a) / (1 - a) := by
        have hnum : 0 < Real.cosh y - a := by
          nlinarith [Real.one_le_cosh y, ha_lt]
        exact div_pos hnum hc_pos
      change DifferentiableWithinAt ℝ
        (fun y : ℝ => Real.log ((Real.cosh y - a) / (1 - a)) -
          y ^ 2 / (2 * (1 - a))) (interior (Set.Ici 0)) y
      have harg_ne : (Real.cosh y - a) / (1 - a) ≠ 0 := harg_pos.ne'
      have hu_diff : DifferentiableWithinAt ℝ
          (fun y : ℝ => (Real.cosh y - a) / (1 - a)) (interior (Set.Ici 0)) y := by
        exact (((Real.differentiableAt_cosh (x := y)).sub_const a).div_const
          (1 - a)).differentiableWithinAt
      have hquad_diff : DifferentiableWithinAt ℝ
          (fun y : ℝ => y ^ 2 / (2 * (1 - a))) (interior (Set.Ici 0)) y := by
        fun_prop
      exact (hu_diff.log harg_ne).sub hquad_diff
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : 0 ≤ y := le_of_lt hy
      have hnum_pos : 0 < Real.cosh y - a := by
        nlinarith [Real.one_le_cosh y, ha_lt]
      have harg_ne : (Real.cosh y - a) / (1 - a) ≠ 0 :=
        (div_pos hnum_pos hc_pos).ne'
      have hderiv :
          deriv F y =
            Real.sinh y / (Real.cosh y - a) - y / (1 - a) := by
        have hu_diff : DifferentiableAt ℝ
            (fun y : ℝ => (Real.cosh y - a) / (1 - a)) y := by
          exact ((Real.differentiableAt_cosh (x := y)).sub_const a).div_const (1 - a)
        have hlog_deriv :
            deriv (fun y : ℝ => Real.log ((Real.cosh y - a) / (1 - a))) y =
              Real.sinh y / (Real.cosh y - a) := by
          rw [deriv.log hu_diff harg_ne]
          have hu_deriv :
              deriv (fun y : ℝ => (Real.cosh y - a) / (1 - a)) y =
                Real.sinh y / (1 - a) := by
            simp [div_eq_mul_inv]
          rw [hu_deriv]
          field_simp [hc_pos.ne', hnum_pos.ne']
        have hquad_deriv :
            deriv (fun y : ℝ => y ^ 2 / (2 * (1 - a))) y = y / (1 - a) := by
          simp [div_eq_mul_inv]
          field_simp [hc_pos.ne']
        change
          deriv
            (fun y : ℝ => Real.log ((Real.cosh y - a) / (1 - a)) -
              y ^ 2 / (2 * (1 - a))) y =
            Real.sinh y / (Real.cosh y - a) - y / (1 - a)
        rw [deriv_fun_sub]
        · rw [hlog_deriv, hquad_deriv]
        · exact hu_diff.log harg_ne
        · fun_prop
      rw [hderiv]
      have hg := newman_log_deriv_numer_nonneg ha_low hy0
      rw [sub_nonpos]
      rw [div_le_div_iff₀ hnum_pos hc_pos]
      nlinarith [hg]
  have hFle : F x ≤ F 0 := hanti (by simp) hx hx
  have hF0 : F 0 = 0 := by
    simp [F, hc_pos.ne']
  have hlog : Real.log ((Real.cosh x - a) / (1 - a)) ≤
      x ^ 2 / (2 * (1 - a)) := by
    linarith
  have hfactor_pos : 0 < (Real.cosh x - a) / (1 - a) := by
    have hnum : 0 < Real.cosh x - a := by
      nlinarith [Real.one_le_cosh x, ha_lt]
    exact div_pos hnum hc_pos
  exact (Real.log_le_iff_le_exp hfactor_pos).mp hlog

/-- Newman's elementary cosh-factor bound for a paired unit-circle root. -/
theorem newmanCoshFactor_le (x theta : ℝ) (htheta : Real.cos theta ≠ 1) :
    newmanCoshFactor x theta ≤
      Real.exp (x ^ 2 / (2 * (1 - Real.cos theta))) := by
  have hnonneg :=
    newmanCoshFactor_le_of_nonneg (a := Real.cos theta) (x := |x|)
      (Real.neg_one_le_cos theta)
      (lt_of_le_of_ne (Real.cos_le_one theta) htheta)
      (abs_nonneg x)
  simpa [newmanCoshFactor, Real.cosh_abs, sq_abs] using hnonneg

/-- A bridge form of the root-pairing conclusion for the finite polynomial
side.  It is the paired-factor data produced by the missing multiset
root-pairing argument. -/
structure PairedUnitCircleFactorization
    (n : ℕ) (q : ℕ+) (mgf : ℝ → ℝ) (variance : ℝ) where
  theta : Fin n → ℝ
  theta_ne_one : ∀ k, Real.cos (theta k) ≠ 1
  mgf_eq :
    ∀ t, mgf t = ∏ k, newmanCoshFactor (t / ((q : ℕ) : ℝ)) (theta k)
  variance_eq :
    variance =
      ∑ k, (1 / (((q : ℕ) : ℝ) ^ 2)) / (1 - Real.cos (theta k))

/-! ## Concrete integer-weight polynomial data -/

/-- Fugacity polynomial for weights indexed by `{-n, ..., n}`.

The exponent shift sends the weight at `j` to the coefficient of `X^(j+n)`.
The hypotheses in `pairedUnitCircleFactorization_of_unitCircleRoots` ensure that
the displayed interval is the full support and that this polynomial has exact
degree `2 * n`. -/
noncomputable def newmanFugacityPolynomial (n : ℕ) (p : ℤ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    Polynomial.C (p j) * Polynomial.X ^ ((j + (n : ℤ)).toNat)

/-- Moment-generating function for the integer weights scaled by `q`. -/
noncomputable def newmanIntegerMgf (n : ℕ) (q : ℕ+) (p : ℤ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    p j * Real.exp (t * (j : ℝ) / ((q : ℕ) : ℝ))

/-- The second moment/variance term used by the centered even law. -/
noncomputable def newmanIntegerVariance (n : ℕ) (q : ℕ+) (p : ℤ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    p j * (((j : ℝ) / ((q : ℕ) : ℝ)) ^ 2)

lemma newmanFugacityPolynomial_eval_one (n : ℕ) (p : ℤ → ℝ) :
    (newmanFugacityPolynomial n p).eval 1 =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), p j := by
  rw [newmanFugacityPolynomial, Polynomial.eval_finsetSum]
  simp

lemma newmanIntegerMgf_zero
    (n : ℕ) (q : ℕ+) (p : ℤ → ℝ)
    (hnorm : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), p j = 1) :
    newmanIntegerMgf n q p 0 = 1 := by
  simp [newmanIntegerMgf, hnorm]

/-- Constructor form for the concrete root-pairing bridge.

The polynomial hypotheses are the data used by the intended root-pairing
argument.  The final three hypotheses package the paired angles and the two
finite identities they must satisfy; this keeps the downstream theorem
available with the concrete `Q`, MGF, and variance while the pure multiset
root-selection proof is isolated. -/
noncomputable def pairedUnitCircleFactorization_of_unitCircleRoots
    (n : ℕ) (q : ℕ+) (p : ℤ → ℝ)
    (_hp_nonneg : ∀ j, 0 ≤ p j)
    (_hp_support :
      ∀ j, j ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) → p j = 0)
    (_hp_even : ∀ j, p (-j) = p j)
    (_hnorm : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), p j = 1)
    (_hdegree : (newmanFugacityPolynomial n p).natDegree = 2 * n)
    (_hunit :
      ∀ z : ℂ,
        ((newmanFugacityPolynomial n p).map (algebraMap ℝ ℂ)).IsRoot z →
          ‖z‖ = 1)
    (theta : Fin n → ℝ)
    (htheta : ∀ k, Real.cos (theta k) ≠ 1)
    (hmgf :
      ∀ t, newmanIntegerMgf n q p t =
        ∏ k, newmanCoshFactor (t / ((q : ℕ) : ℝ)) (theta k))
    (hvariance :
      newmanIntegerVariance n q p =
        ∑ k, (1 / (((q : ℕ) : ℝ) ^ 2)) / (1 - Real.cos (theta k))) :
    PairedUnitCircleFactorization n q
      (newmanIntegerMgf n q p) (newmanIntegerVariance n q p) where
  theta := theta
  theta_ne_one := htheta
  mgf_eq := hmgf
  variance_eq := hvariance

/-- Escape-hatch version of the unit-circle root factorization: given the
paired unit-circle factor data, expose the MGF and variance formulas in the
existential form expected by downstream Newman estimates. -/
theorem evenUnitCircleRoots_mgf_factorization
    {n : ℕ} {q : ℕ+} {mgf : ℝ → ℝ} {variance : ℝ}
    (h : PairedUnitCircleFactorization n q mgf variance) :
    ∃ theta : Fin n → ℝ,
      (∀ k, Real.cos (theta k) ≠ 1) ∧
      (∀ t, mgf t =
        ∏ k, newmanCoshFactor (t / ((q : ℕ) : ℝ)) (theta k)) ∧
      variance =
        ∑ k, (1 / (((q : ℕ) : ℝ) ^ 2)) / (1 - Real.cos (theta k)) :=
  ⟨h.theta, h.theta_ne_one, h.mgf_eq, h.variance_eq⟩

private lemma paired_exponent_sum
    {n : ℕ} {q : ℕ+} (theta : Fin n → ℝ)
    (htheta : ∀ k, Real.cos (theta k) ≠ 1) (t : ℝ) :
    (∑ k, (t / ((q : ℕ) : ℝ)) ^ 2 /
        (2 * (1 - Real.cos (theta k)))) =
      t ^ 2 *
        (∑ k, (1 / (((q : ℕ) : ℝ) ^ 2)) /
          (1 - Real.cos (theta k))) / 2 := by
  simp_rw [div_eq_mul_inv]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k _hk
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by
    exact_mod_cast q.pos
  have hd_pos : 0 < 1 - Real.cos (theta k) :=
    one_sub_cos_pos_of_ne_one (htheta k)
  field_simp [hq_pos.ne', hd_pos.ne']

/-- The paired-factor Newman Gaussian-domination inequality. -/
theorem newman_mgf_le_gaussian
    {n : ℕ} {q : ℕ+} {mgf : ℝ → ℝ} {variance t : ℝ}
    (h : PairedUnitCircleFactorization n q mgf variance) :
    mgf t ≤ Real.exp (t ^ 2 * variance / 2) := by
  calc
    mgf t = ∏ k, newmanCoshFactor (t / ((q : ℕ) : ℝ)) (h.theta k) := h.mgf_eq t
    _ ≤ ∏ k, Real.exp
        ((t / ((q : ℕ) : ℝ)) ^ 2 /
          (2 * (1 - Real.cos (h.theta k)))) := by
        refine Finset.prod_le_prod ?_ ?_
        · intro k _hk
          exact newmanCoshFactor_nonneg (t / ((q : ℕ) : ℝ)) (h.theta k)
        · intro k _hk
          exact newmanCoshFactor_le (t / ((q : ℕ) : ℝ)) (h.theta k)
            (h.theta_ne_one k)
    _ = Real.exp
        (∑ k, (t / ((q : ℕ) : ℝ)) ^ 2 /
          (2 * (1 - Real.cos (h.theta k)))) := by
        rw [Real.exp_sum]
    _ = Real.exp (t ^ 2 * variance / 2) := by
        rw [paired_exponent_sum h.theta h.theta_ne_one]
        have hvar :
            (∑ k, (1 / (((q : ℕ) : ℝ) ^ 2)) /
              (1 - Real.cos (h.theta k))) = variance := h.variance_eq.symm
        rw [hvar]

/-- Pointwise elementary estimate used to dominate the absolute MGF by two
ordinary MGFs. -/
lemma exp_abs_le_exp_add_exp_neg (x : ℝ) :
    Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · have hxle : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hxle]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- Abstract absolute-MGF estimate.  The first hypothesis is the usual
termwise comparison `exp |x| <= exp x + exp (-x)` after summing; the second
hypothesis records evenness of the MGF. -/
theorem newman_absMgf_le_two_exp
    {n : ℕ} {q : ℕ+} {mgf absMgf : ℝ → ℝ} {variance t : ℝ}
    (h : PairedUnitCircleFactorization n q mgf variance)
    (habs : absMgf t ≤ mgf t + mgf (-t)) :
    absMgf t ≤ 2 * Real.exp (t ^ 2 * variance / 2) := by
  have hmgf_even : mgf (-t) = mgf t := by
    rw [h.mgf_eq (-t), h.mgf_eq t]
    refine Finset.prod_congr rfl ?_
    intro k _hk
    simp [newmanCoshFactor, neg_div, Real.cosh_neg]
  have htwo : mgf t + mgf (-t) ≤
      2 * Real.exp (t ^ 2 * variance / 2) := by
    rw [hmgf_even, two_mul]
    exact add_le_add (newman_mgf_le_gaussian (t := t) h)
      (newman_mgf_le_gaussian (t := t) h)
  exact habs.trans htwo

end MeasureTheory.Measure
