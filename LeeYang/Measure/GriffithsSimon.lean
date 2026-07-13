/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael R. Douglas
-/

import LeeYang.Measure.NewmanPolynomial
import Mathlib.Topology.Order.OrderClosed

/-!
# Griffiths-Simon MGF limit passage

This file provides the inequality-first Griffiths-Simon bridge.  The
continuous-spin target is represented only by the MGF-level outputs of a
Griffiths-Simon approximation: finite Ising approximant MGFs satisfying
Newman's Gaussian bound, pointwise MGF convergence, and variance convergence.

The construction of a concrete Wick measure as a weak limit of
Asano-rescaled Ising measures is deliberately deferred.  This module assumes
those construction outputs as bundled hypotheses and proves that Newman's
Gaussian MGF inequality passes to the limit.  No zero tracking or Hurwitz
theorem is used here.

## References

* B. Simon, *The P(φ)₂ Euclidean (Quantum) Field Theory*, Princeton
  (1974), Ch. VIII.
* R. B. Griffiths, *Rigorous results for Ising ferromagnets of
  arbitrary spin*, J. Math. Phys. 10 (1969), 1559–1565.
* G. S. Sylvester, *Continuous-spin Ising ferromagnets*,
  Ann. Phys. 102 (1976), 88–105.
-/

namespace MeasureTheory.Measure

/-- Griffiths-Simon approximation data for a target real measure, at the MGF
level.  The fields are the outputs a Griffiths-Simon construction provides: a
sequence of approximant MGFs each satisfying Newman's Gaussian bound, converging
pointwise to the target MGF, with converging variances. -/
structure GriffithsSimonMGFData (mgf : ℝ → ℝ) (variance : ℝ) where
  approxMgf : ℕ → ℝ → ℝ
  approxVar : ℕ → ℝ
  /-- Each approximant obeys Newman's bound, supplied in finite volume by
  `newman_mgf_le_gaussian`. -/
  approx_le : ∀ n t, approxMgf n t ≤ Real.exp (t ^ 2 * approxVar n / 2)
  /-- Pointwise MGF convergence, supplied by the weak-limit construction. -/
  mgf_tendsto : ∀ t,
    Filter.Tendsto (fun n => approxMgf n t) Filter.atTop (nhds (mgf t))
  /-- Variance convergence along the same approximants. -/
  var_tendsto : Filter.Tendsto approxVar Filter.atTop (nhds variance)

namespace GriffithsSimonMGFData

/-- Package paired finite-Ising Newman data into the Griffiths-Simon MGF bundle.

For each approximant, `PairedUnitCircleFactorization` discharges the
`approx_le` field through `newman_mgf_le_gaussian`; the two convergence
hypotheses are the remaining Griffiths-Simon limit inputs. -/
noncomputable def of_paired
    {mgf : ℝ → ℝ} {variance : ℝ}
    (approxMgf : ℕ → ℝ → ℝ) (approxVar : ℕ → ℝ)
    {pairCount : ℕ → ℕ} {scale : ℕ → ℕ+}
    (paired : ∀ n,
      PairedUnitCircleFactorization (pairCount n) (scale n)
        (approxMgf n) (approxVar n))
    (mgf_tendsto : ∀ t,
      Filter.Tendsto (fun n => approxMgf n t) Filter.atTop (nhds (mgf t)))
    (var_tendsto : Filter.Tendsto approxVar Filter.atTop (nhds variance)) :
    GriffithsSimonMGFData mgf variance where
  approxMgf := approxMgf
  approxVar := approxVar
  approx_le := fun n t => newman_mgf_le_gaussian (t := t) (paired n)
  mgf_tendsto := mgf_tendsto
  var_tendsto := var_tendsto

end GriffithsSimonMGFData

/-- Newman's Gaussian MGF bound passes through a Griffiths-Simon MGF limit. -/
theorem newman_mgf_le_gaussian_of_griffithsSimon
    {mgf : ℝ → ℝ} {variance : ℝ} (h : GriffithsSimonMGFData mgf variance) (t : ℝ) :
    mgf t ≤ Real.exp (t ^ 2 * variance / 2) := by
  refine le_of_tendsto_of_tendsto' (h.mgf_tendsto t) ?_ (fun n => h.approx_le n t)
  have hcont : Continuous fun v : ℝ => Real.exp (t ^ 2 * v / 2) := by
    fun_prop
  exact (hcont.tendsto variance).comp h.var_tendsto

/-- The `K = 2` absolute-MGF form consumed downstream by the continuous-spin
application. -/
theorem newman_absMgf_le_two_exp_of_griffithsSimon
    {mgf absMgf : ℝ → ℝ} {variance : ℝ}
    (h : GriffithsSimonMGFData mgf variance)
    (hmgf_even : ∀ t, mgf (-t) = mgf t)
    (habs : ∀ t, absMgf t ≤ mgf t + mgf (-t)) (t : ℝ) :
    absMgf t ≤ 2 * Real.exp (t ^ 2 * variance / 2) := by
  have ht : mgf t ≤ Real.exp (t ^ 2 * variance / 2) :=
    newman_mgf_le_gaussian_of_griffithsSimon h t
  have ht_from_neg : mgf t ≤ Real.exp (t ^ 2 * variance / 2) := by
    simpa [hmgf_even t] using newman_mgf_le_gaussian_of_griffithsSimon h (-t)
  have htwo : mgf t + mgf (-t) ≤ 2 * Real.exp (t ^ 2 * variance / 2) := by
    rw [hmgf_even t, two_mul]
    exact add_le_add ht ht_from_neg
  exact (habs t).trans htwo

end MeasureTheory.Measure

#print axioms MeasureTheory.Measure.newman_mgf_le_gaussian_of_griffithsSimon
#print axioms MeasureTheory.Measure.newman_absMgf_le_two_exp_of_griffithsSimon
