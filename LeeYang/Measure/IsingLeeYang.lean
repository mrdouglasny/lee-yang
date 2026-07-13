/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael R. Douglas
-/

import LeeYang.Polynomial.Asano
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Ising Lee-Yang polynomials

This file packages the finite ferromagnetic Ising edge factor in the
fugacity normalization where a spin contributes either `1` or `z_x`.
For a single edge `(u, v)` with coupling `J`, the two-spin factor is

`e^J z_u z_v + e^{-J} z_u + e^{-J} z_v + e^J`.

The Asano-compatible presentation contracts at `u` the bilinear with
coefficients

* `A = e^J X_v + e^{-J}`,
* `B = C = 0`,
* `D = e^{-J} X_v + e^J`.

The contracted factor is the displayed two-spin polynomial.  For a list
of oriented edges we define `isingPartitionMv` as the corresponding
`iteratedAsano` product.  This is the edge-expanded finite Ising
polynomial consumed by the existing polynomial engine.

The diagonal specialization theorem is deliberately split in two:
`diagonalSpecialization_isOpenUnitDiskZeroFree` proves the positive
integer-weight open-disk exclusion from multivariate polydisk
zero-freeness, while `diagonal_unitCircleRoots` records the standard
last step from open-disk exclusion plus reciprocal root symmetry to
unit-circle roots.  The `w i = 0` marginalization case is not included
in this first version; use the hypothesis `0 < w i`.
-/

open scoped BigOperators
open scoped Polynomial

namespace Polynomial

/-- A univariate complex polynomial is zero-free in the open unit disk. -/
def IsOpenUnitDiskZeroFree (p : ℂ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0

namespace IsOpenUnitDiskZeroFree

theorem ne_zero {p : ℂ[X]} (hp : p.IsOpenUnitDiskZeroFree) : p ≠ 0 := hp.1

theorem eval_ne_zero {p : ℂ[X]} (hp : p.IsOpenUnitDiskZeroFree)
    {z : ℂ} (hz : ‖z‖ < 1) : p.eval z ≠ 0 :=
  hp.2 z hz

end IsOpenUnitDiskZeroFree

end Polynomial

namespace LeeYang

namespace Ising

open MvPolynomial

/-! ## One-edge estimates -/

private lemma normSq_affine (a b : ℝ) (x : ℂ) :
    Complex.normSq ((a : ℂ) * x + (b : ℂ)) =
      a ^ 2 * Complex.normSq x + b ^ 2 + 2 * a * b * x.re := by
  rw [Complex.normSq_add]
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
  simp [Complex.mul_re, Complex.conj_ofReal]
  ring

private lemma norm_affine_le_norm_affine {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a)
    {x : ℂ} (hx : ‖x‖ < 1) :
    ‖(a : ℂ) * x + (b : ℂ)‖ ≤ ‖(b : ℂ) * x + (a : ℂ)‖ := by
  have ha0 : 0 ≤ a := hb0.trans hba
  have hxSq : Complex.normSq x < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simpa using (sq_lt_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx
  have hsq_ab : b ^ 2 ≤ a ^ 2 := (sq_le_sq₀ hb0 ha0).mpr hba
  have hsq :
      ‖(a : ℂ) * x + (b : ℂ)‖ ^ 2 ≤
        ‖(b : ℂ) * x + (a : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [normSq_affine, normSq_affine]
    nlinarith [Complex.normSq_nonneg x, le_of_lt hxSq, hsq_ab]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma affine_right_ne_zero {a b : ℝ} (hb0 : 0 < b) (hba : b ≤ a)
    {x : ℂ} (hx : ‖x‖ < 1) :
    (b : ℂ) * x + (a : ℂ) ≠ 0 := by
  have ha0 : 0 < a := lt_of_lt_of_le hb0 hba
  have hnorm_lt : ‖(b : ℂ) * x‖ < ‖(a : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    exact (mul_lt_of_lt_one_right hb0 hx).trans_le hba
  intro hzero
  have hEq : (a : ℂ) = -((b : ℂ) * x) := by
    linear_combination hzero
  have hnorm_eq : ‖(a : ℂ)‖ = ‖(b : ℂ) * x‖ := by
    rw [hEq, norm_neg]
  linarith

private lemma affine_bilinear_ne_zero {a b : ℝ} (hb0 : 0 < b) (hba : b ≤ a)
    {x z w : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ((a : ℂ) * x + (b : ℂ)) * (z * w) + ((b : ℂ) * x + (a : ℂ)) ≠ 0 := by
  set A : ℂ := (a : ℂ) * x + (b : ℂ)
  set D : ℂ := (b : ℂ) * x + (a : ℂ)
  have hAD : ‖A‖ ≤ ‖D‖ := by
    simpa [A, D, add_comm] using
      norm_affine_le_norm_affine (a := a) (b := b) hb0.le hba hx
  have hD0 : D ≠ 0 := by
    simpa [D, add_comm] using affine_right_ne_zero (a := a) (b := b) hb0 hba hx
  have hzw : ‖z * w‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg z) hz hw.le
  intro hzero
  have hD_eq : D = -(A * (z * w)) := by
    linear_combination hzero
  have hDnorm : ‖D‖ = ‖A‖ * ‖z * w‖ := by
    rw [hD_eq, norm_neg, norm_mul]
  have hApos : 0 < ‖A‖ := by
    by_contra hnot
    have hA0 : ‖A‖ = 0 := le_antisymm (le_of_not_gt hnot) (norm_nonneg A)
    have hDnorm0 : ‖D‖ = 0 := by
      simp [hDnorm, hA0]
    exact hD0 (norm_eq_zero.mp hDnorm0)
  have hDltA : ‖D‖ < ‖A‖ := by
    rw [hDnorm]
    exact mul_lt_of_lt_one_right hApos hzw
  exact (not_lt_of_ge hAD) hDltA

/-! ## Ising edge factors and Asano steps -/

/-- The two-spin fugacity factor for an edge `(u, v)` with coupling `J`. -/
noncomputable def isingEdgeFactor {σ : Type*} (u v : σ) (J : ℝ) :
    MvPolynomial σ ℂ :=
  MvPolynomial.C ((Real.exp J : ℝ) : ℂ) * MvPolynomial.X u * MvPolynomial.X v +
    MvPolynomial.C ((Real.exp (-J) : ℝ) : ℂ) * MvPolynomial.X u +
    MvPolynomial.C ((Real.exp (-J) : ℝ) : ℂ) * MvPolynomial.X v +
    MvPolynomial.C ((Real.exp J : ℝ) : ℂ)

/-- The single-spin fugacity factor in the `1 + z_x` convention. -/
noncomputable def isingSingleSite {σ : Type*} (u : σ) : MvPolynomial σ ℂ :=
  1 + MvPolynomial.X u

/-- The Asano bilinear whose in-place contraction at `u` is the two-spin factor. -/
noncomputable def isingEdgeBilinear {σ : Type*} (_u v : σ) (J : ℝ) :
    Polynomial.Bilinear (MvPolynomial σ ℂ) where
  A := MvPolynomial.C ((Real.exp J : ℝ) : ℂ) * MvPolynomial.X v +
    MvPolynomial.C ((Real.exp (-J) : ℝ) : ℂ)
  B := 0
  C := 0
  D := MvPolynomial.C ((Real.exp (-J) : ℝ) : ℂ) * MvPolynomial.X v +
    MvPolynomial.C ((Real.exp J : ℝ) : ℂ)

/-- Contracting the Asano edge bilinear recovers the two-spin fugacity factor. -/
theorem asanoContractInPlace_isingEdgeBilinear {σ : Type*} (u v : σ) (J : ℝ) :
    MvPolynomial.asanoContractInPlace (σ := σ) u (isingEdgeBilinear u v J) =
      isingEdgeFactor u v J := by
  unfold MvPolynomial.asanoContractInPlace MvPolynomial.applySingleAsanoContract
    MvPolynomial.embedUnivariate Polynomial.asanoContract isingEdgeBilinear isingEdgeFactor
  simp
  ring_nf

/-- The oriented edge list converted to the `iteratedAsano` step format. -/
noncomputable def isingSteps {σ : Type*} (J : σ → σ → ℝ) (edges : List (σ × σ)) :
    List (σ × Polynomial.Bilinear (MvPolynomial σ ℂ)) :=
  edges.map fun e => (e.1, isingEdgeBilinear e.1 e.2 (J e.1 e.2))

/-- The finite edge-expanded Ising partition polynomial assembled by iterated Asano factors. -/
noncomputable def isingPartitionMv {σ : Type*} (J : σ → σ → ℝ)
    (edges : List (σ × σ)) : MvPolynomial σ ℂ :=
  MvPolynomial.iteratedAsano (σ := σ) (isingSteps J edges)

theorem isingEdgeBilinear_nonvanishing {σ : Type*} {u v : σ} {J : ℝ}
    (hJ : 0 ≤ J) :
    ∀ x : σ → ℂ, (∀ i, ‖x i‖ < 1) →
      ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
        MvPolynomial.eval x
          (Polynomial.Bilinear.eval (isingEdgeBilinear u v J)
            (MvPolynomial.C z) (MvPolynomial.C w)) ≠ 0 := by
  intro x hx z w hz hw
  have hb0 : 0 < Real.exp (-J) := Real.exp_pos _
  have hba : Real.exp (-J) ≤ Real.exp J := by
    exact Real.exp_le_exp.mpr (by linarith)
  simpa [isingEdgeBilinear, Polynomial.Bilinear.eval, MvPolynomial.eval_add,
    MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, add_assoc,
    mul_assoc, mul_left_comm, mul_comm] using
      affine_bilinear_ne_zero (a := Real.exp J) (b := Real.exp (-J))
        hb0 hba (x := x v) (z := z) (w := w) (hx v) hz hw

/-- Ferromagnetic edge couplings give a polydisk-zero-free Ising partition polynomial. -/
theorem isingPartitionMv_isPolydiskZeroFree {σ : Type*} (J : σ → σ → ℝ)
    (edges : List (σ × σ))
    (hJ : ∀ e ∈ edges, 0 ≤ J e.1 e.2) :
    MvPolynomial.IsPolydiskZeroFree (isingPartitionMv (σ := σ) J edges) := by
  classical
  unfold isingPartitionMv
  refine MvPolynomial.iteratedAsano_isPolydiskZeroFree
    (σ := σ) (steps := isingSteps J edges) ?_
  intro s hs x hx z w hz hw
  rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
  exact isingEdgeBilinear_nonvanishing (u := e.1) (v := e.2)
    (J := J e.1 e.2) (hJ e he) x hx z w hz hw

/-! ## Diagonal specialization -/

/-- Substitute `X i = z ^ w i` in a multivariate polynomial. -/
noncomputable def diagonalSpecialization {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℂ) : ℂ[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.X ^ w i) P

@[simp] theorem diagonalSpecialization_eval {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℂ) (z : ℂ) :
    (diagonalSpecialization w P).eval z =
      MvPolynomial.eval (fun i => z ^ w i) P := by
  unfold diagonalSpecialization MvPolynomial.eval
  rw [MvPolynomial.polynomial_eval_eval₂]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  change MvPolynomial.eval₂ ((Polynomial.evalRingHom z).comp Polynomial.C)
      (fun i => z ^ w i) P =
    MvPolynomial.eval₂ (RingHom.id ℂ) (fun i => z ^ w i) P
  congr 1
  ext c
  simp

theorem diagonalSpecialization_isOpenUnitDiskZeroFree {σ : Type*}
    {w : σ → ℕ} {P : MvPolynomial σ ℂ}
    (hP : MvPolynomial.IsPolydiskZeroFree P)
    (hwpos : ∀ i, 0 < w i) :
    (diagonalSpecialization w P).IsOpenUnitDiskZeroFree := by
  refine ⟨?_, ?_⟩
  · intro hzero
    have hval : (diagonalSpecialization w P).eval 0 ≠ 0 := by
      rw [diagonalSpecialization_eval]
      exact hP.2 (fun i => (0 : ℂ) ^ w i) (by
        intro i
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg (0 : ℂ)) (by norm_num) (Nat.ne_of_gt (hwpos i)))
    simp [hzero] at hval
  · intro z hz
    rw [diagonalSpecialization_eval]
    exact hP.2 (fun i => z ^ w i) (by
      intro i
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (Nat.ne_of_gt (hwpos i)))

/-- The diagonal specialization of a ferromagnetic Ising polynomial has no open-disk roots
for strictly positive integer weights. -/
theorem isingPartitionMv_diagonal_isOpenUnitDiskZeroFree {σ : Type*}
    (J : σ → σ → ℝ) (edges : List (σ × σ)) {w : σ → ℕ}
    (hJ : ∀ e ∈ edges, 0 ≤ J e.1 e.2) (hwpos : ∀ i, 0 < w i) :
    (diagonalSpecialization w (isingPartitionMv (σ := σ) J edges)).IsOpenUnitDiskZeroFree :=
  diagonalSpecialization_isOpenUnitDiskZeroFree
    (isingPartitionMv_isPolydiskZeroFree (σ := σ) J edges hJ) hwpos

private def isingDiagonalDegree {σ : Type*} (w : σ → ℕ) : List (σ × σ) → ℕ
  | [] => 0
  | e :: edges => w e.1 + w e.2 + isingDiagonalDegree w edges

private theorem diagonalSpecialization_mul {σ : Type*} (w : σ → ℕ)
    (P Q : MvPolynomial σ ℂ) :
    diagonalSpecialization w (P * Q) = diagonalSpecialization w P * diagonalSpecialization w Q := by
  simp [diagonalSpecialization]

private theorem isingPartitionMv_cons {σ : Type*} (J : σ → σ → ℝ) (e : σ × σ)
    (edges : List (σ × σ)) :
    isingPartitionMv (σ := σ) J (e :: edges) =
      isingEdgeFactor e.1 e.2 (J e.1 e.2) * isingPartitionMv (σ := σ) J edges := by
  simp [isingPartitionMv, isingSteps, MvPolynomial.iteratedAsano,
    asanoContractInPlace_isingEdgeBilinear]

private theorem diagonalSpecialization_isingEdgeFactor_eval_inv {σ : Type*}
    (w : σ → ℕ) (u v : σ) (J : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (diagonalSpecialization w (isingEdgeFactor u v J)).eval z⁻¹ =
      (z ^ (w u + w v))⁻¹ *
        (diagonalSpecialization w (isingEdgeFactor u v J)).eval z := by
  rw [diagonalSpecialization_eval, diagonalSpecialization_eval]
  simp only [isingEdgeFactor, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_add, map_mul, pow_add, inv_pow]
  field_simp [hz]
  ring

private theorem isingPartitionMv_diagonal_eval_inv {σ : Type*}
    (J : σ → σ → ℝ) (edges : List (σ × σ)) (w : σ → ℕ) {z : ℂ} (hz : z ≠ 0) :
    (diagonalSpecialization w (isingPartitionMv (σ := σ) J edges)).eval z⁻¹ =
      (z ^ isingDiagonalDegree w edges)⁻¹ *
        (diagonalSpecialization w (isingPartitionMv (σ := σ) J edges)).eval z := by
  induction edges with
  | nil =>
      simp [isingPartitionMv, isingSteps, MvPolynomial.iteratedAsano, isingDiagonalDegree]
  | cons e edges ih =>
      rw [isingPartitionMv_cons]
      rw [diagonalSpecialization_mul]
      simp only [Polynomial.eval_mul]
      rw [diagonalSpecialization_isingEdgeFactor_eval_inv (w := w) (u := e.1) (v := e.2)
        (J := J e.1 e.2) hz, ih]
      simp [isingDiagonalDegree, pow_add, mul_assoc, mul_left_comm, mul_comm]

private theorem diagonalSpecialization_isingEdgeFactor_eval_zero {σ : Type*}
    (w : σ → ℕ) (hwpos : ∀ i, 0 < w i) (u v : σ) (J : ℝ) :
    (diagonalSpecialization w (isingEdgeFactor u v J)).eval 0 =
      ((Real.exp J : ℝ) : ℂ) := by
  rw [diagonalSpecialization_eval]
  simp [isingEdgeFactor, Nat.ne_of_gt (hwpos u), Nat.ne_of_gt (hwpos v)]

private theorem diagonalSpecialization_isingEdgeFactor_eval_zero_ne_zero {σ : Type*}
    (w : σ → ℕ) (hwpos : ∀ i, 0 < w i) (u v : σ) (J : ℝ) :
    (diagonalSpecialization w (isingEdgeFactor u v J)).eval 0 ≠ 0 := by
  rw [diagonalSpecialization_isingEdgeFactor_eval_zero (w := w) hwpos]
  exact_mod_cast Real.exp_ne_zero J

private theorem isingPartitionMv_diagonal_eval_zero_ne_zero {σ : Type*}
    (J : σ → σ → ℝ) (edges : List (σ × σ)) (w : σ → ℕ) (hwpos : ∀ i, 0 < w i) :
    (diagonalSpecialization w (isingPartitionMv (σ := σ) J edges)).eval 0 ≠ 0 := by
  induction edges with
  | nil =>
      simp [isingPartitionMv, isingSteps, MvPolynomial.iteratedAsano, diagonalSpecialization]
  | cons e edges ih =>
      rw [isingPartitionMv_cons, diagonalSpecialization_mul, Polynomial.eval_mul]
      exact mul_ne_zero
        (diagonalSpecialization_isingEdgeFactor_eval_zero_ne_zero (w := w) hwpos e.1 e.2
          (J e.1 e.2)) ih

/-- Spin-flip reciprocity for the concrete diagonal Ising specialization. -/
theorem isingDiagonal_reciprocal {σ : Type*}
    (J : σ → σ → ℝ) (edges : List (σ × σ)) {w : σ → ℕ} (hwpos : ∀ i, 0 < w i) :
    ∀ z : ℂ,
      (diagonalSpecialization w (isingPartitionMv (σ := σ) J edges)).IsRoot z →
        (diagonalSpecialization w (isingPartitionMv (σ := σ) J edges)).IsRoot z⁻¹ := by
  intro z hzroot
  by_cases hz0 : z = 0
  · rw [hz0, Polynomial.IsRoot] at hzroot
    exact (isingPartitionMv_diagonal_eval_zero_ne_zero (J := J) (edges := edges) (w := w)
      hwpos hzroot).elim
  · rw [Polynomial.IsRoot] at hzroot ⊢
    rw [isingPartitionMv_diagonal_eval_inv (J := J) (edges := edges) (w := w) hz0]
    simp [hzroot]

/-- Open-disk exclusion plus reciprocal closure of roots forces unit-circle roots. -/
theorem diagonal_unitCircleRoots {σ : Type*} {w : σ → ℕ} {P : MvPolynomial σ ℂ}
    (hP : MvPolynomial.IsPolydiskZeroFree P) (hwpos : ∀ i, 0 < w i)
    (hrecip :
      ∀ z : ℂ, (diagonalSpecialization w P).IsRoot z →
        (diagonalSpecialization w P).IsRoot z⁻¹) :
    (diagonalSpecialization w P).LeeYangCircle := by
  classical
  let Q : ℂ[X] := diagonalSpecialization w P
  have hQdisk : Q.IsOpenUnitDiskZeroFree := by
    simpa [Q] using diagonalSpecialization_isOpenUnitDiskZeroFree
      (w := w) (P := P) hP hwpos
  refine ⟨hQdisk.ne_zero, ?_⟩
  intro z hzroot
  by_cases hlt : ‖z‖ < 1
  · rw [Polynomial.IsRoot] at hzroot
    exact (hQdisk.eval_ne_zero hlt hzroot).elim
  have hge : 1 ≤ ‖z‖ := by
    exact le_of_not_gt hlt
  by_cases hgt : 1 < ‖z‖
  · have hinv_lt : ‖z⁻¹‖ < 1 := by
      rw [norm_inv]
      exact (inv_lt_one₀ (lt_trans zero_lt_one hgt)).mpr hgt
    have hroot_inv : Q.IsRoot z⁻¹ := by
      simpa [Q] using hrecip z (by simpa [Q] using hzroot)
    rw [Polynomial.IsRoot] at hroot_inv
    exact (hQdisk.eval_ne_zero hinv_lt hroot_inv).elim
  · have hle : ‖z‖ ≤ 1 := le_of_not_gt hgt
    exact le_antisymm hle hge

/-- Concrete ferromagnetic Ising diagonal specializations have all roots on the unit circle. -/
theorem isingDiagonal_leeYangCircle {σ : Type*}
    (J : σ → σ → ℝ) (edges : List (σ × σ)) {w : σ → ℕ}
    (hJ : ∀ e ∈ edges, 0 ≤ J e.1 e.2) (hwpos : ∀ i, 0 < w i) :
    (diagonalSpecialization w (isingPartitionMv (σ := σ) J edges)).LeeYangCircle :=
  diagonal_unitCircleRoots
    (P := isingPartitionMv (σ := σ) J edges)
    (isingPartitionMv_isPolydiskZeroFree (σ := σ) J edges hJ) hwpos
    (isingDiagonal_reciprocal (σ := σ) J edges hwpos)

end Ising

end LeeYang

#print axioms LeeYang.Ising.isingPartitionMv_isPolydiskZeroFree
#print axioms LeeYang.Ising.diagonal_unitCircleRoots
#print axioms LeeYang.Ising.isingDiagonal_leeYangCircle
