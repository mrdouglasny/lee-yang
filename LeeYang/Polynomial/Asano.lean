/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael R. Douglas
-/
import LeeYang.Polynomial.RealZeros
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Asano contractions

The Asano contraction (Asano 1970; Ruelle 1971; Lieb-Sokal 1981) is an
algebraic operation that takes a **bivariate** polynomial of degree
≤ 1 in each variable separately,

  `p(z, w) = A · z·w + B · z + C · w + D`

and produces the univariate polynomial

  `(asanoContract p)(t) := A · t + D`.

That is: the constant + bilinear part survives, the linear-only parts
are dropped. Asano's lemma states that this operation **preserves
zero-region structure** under specific hypotheses: if `p` has no zeros
in the open polydisk `|z| < 1, |w| < 1`, then `asanoContract p` has
no zeros in the open disk `|t| < 1`.

Iterated over a graph (the graph's edge set), Asano contractions are
the standard route to the Lee-Yang theorem for graph partition
functions in the imaginary-axis (Newman) form.

## Main definitions

* `Polynomial.bilinear` — encode a bilinear `A·zw + B·z + C·w + D`
  as a structure for clean manipulation.
* `Polynomial.asanoContract` — the contraction operation
  `bilinear ↦ Polynomial ℂ`.

## Main theorems

* `Polynomial.asanoContract_apply` — the explicit formula
  `(asanoContract b).eval t = b.A · t + b.D`.

## Main theorems (planned later)

* `Polynomial.asanoContract_preserves_zeroRegion` — Asano's main
  lemma: zero-free polydisk ⟹ zero-free disk for the contraction.
* `Polynomial.iteratedAsano` — iteration over a `SimpleGraph V` with
  edge weights, producing a Lee-Yang-class polynomial from a product
  of bilinear-class factors.
* `Polynomial.leeYang_partitionFunction_ising` — application to the
  Ising partition function on an arbitrary finite graph.

## References

* T. Asano, *Theorems on the partition functions of the Heisenberg
  ferromagnets*, J. Phys. Soc. Japan 29 (1970), 350-359.
* D. Ruelle, *Extension of the Lee-Yang circle theorem*, Phys. Rev.
  Lett. 26 (1971), 303-304.
* E. H. Lieb and A. Sokal, *A general Lee-Yang theorem for one-
  component and multicomponent ferromagnets*, Comm. Math. Phys. 80
  (1981), 153-179.
-/

namespace Polynomial

/-! ## Bilinear polynomials

A polynomial of degree ≤ 1 in each of two variables separately. We
encode it as a record `(A, B, C, D)` corresponding to the coefficients
of `(zw, z, w, 1)`. -/

/-- A bilinear polynomial in two variables: `A · z·w + B · z + C · w + D`.
This is the input shape for the Asano contraction. -/
@[ext] structure Bilinear (R : Type*) where
  /-- Coefficient of `z·w`. -/
  A : R
  /-- Coefficient of `z`. -/
  B : R
  /-- Coefficient of `w`. -/
  C : R
  /-- Constant term. -/
  D : R

namespace Bilinear

variable {R : Type*} [CommRing R]

/-- Evaluate a bilinear polynomial at `(z, w)`. -/
def eval (b : Bilinear R) (z w : R) : R :=
  b.A * (z * w) + b.B * z + b.C * w + b.D

@[simp] theorem eval_def (b : Bilinear R) (z w : R) :
    b.eval z w = b.A * (z * w) + b.B * z + b.C * w + b.D := rfl

/-- Symmetric bilinear: `B = C`. The case of interest for Lee-Yang
on undirected graphs (the coupling `z₁ ↦ z₂` is the same as `z₂ ↦ z₁`). -/
def IsSymmetric (b : Bilinear R) : Prop := b.B = b.C

theorem eval_symm {b : Bilinear R} (hb : b.IsSymmetric) (z w : R) :
    b.eval z w = b.eval w z := by
  unfold eval
  rw [hb]
  ring

end Bilinear

/-! ## Asano contraction -/

/-- The **Asano contraction** of a bilinear polynomial `b = A·zw + B·z + C·w + D`
is the univariate polynomial `A · t + D` (the off-diagonal corners of the
2×2 coefficient matrix). The linear-only terms `B · z` and `C · w` are
dropped; only the constant and the bilinear coefficient survive.

The contraction is the key algebraic step in proving the Lee-Yang
theorem by iterating over the edges of a graph. -/
noncomputable def asanoContract {R : Type*} [CommRing R] (b : Bilinear R) : R[X] :=
  C b.A * X + C b.D

/-- The Asano contraction evaluated at `t` returns `A · t + D`. -/
@[simp] theorem asanoContract_eval {R : Type*} [CommRing R]
    (b : Bilinear R) (t : R) :
    (asanoContract b).eval t = b.A * t + b.D := by
  simp [asanoContract]

/-! ## Asano's main lemma (zero-region preservation)

**Asano (1970)**: If a bilinear polynomial `p(z, w) = A·zw + B·z + C·w + D`
has no zeros in the open polydisk `‖z‖ < 1 ∧ ‖w‖ < 1`, then the Asano
contraction `Q(t) = A·t + D` has no zeros in the open disk `‖t‖ < 1`.

This is the algebraic engine of the Lee-Yang theorem: iterated over the
edges of a graph, it propagates the "no zeros in the open polydisk"
property of a product of bilinear factors all the way down to a
univariate "no zeros in the open disk" property.

The proof case-splits on `A = 0` vs `A ≠ 0`. The `A = 0` case is purely
algebraic (proved here in `asanoContract_no_zero_of_polydisk_no_zero_A_zero`).
The `A ≠ 0` case reduces to a **polydisk-to-disk surjectivity** sub-lemma:
any `c : ℂ` with `‖c‖ < 1` can be written as `c = z · w` with
`‖z‖, ‖w‖ < 1` (e.g., `z = c/√‖c‖` and `w = (√‖c‖ : ℂ)`). The sub-lemma
is deferred to a follow-up step; the full Asano main lemma signature
is recorded here to fix the API. -/

/-- **Special case A = 0**: a bilinear with `A = 0` reduces to
`p(z, w) = B·z + C·w + D`. "No zero in open polydisk" applied at
`(z, w) = (0, 0)` immediately gives `D ≠ 0`, so the contraction
`Q(t) = D` (a nonzero constant) has no zero anywhere — in particular
no zero in the open disk `‖t‖ < 1`. -/
theorem asanoContract_no_zero_of_polydisk_no_zero_A_zero
    (b : Bilinear ℂ) (hA : b.A = 0)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → b.eval z w ≠ 0) :
    ∀ t : ℂ, ‖t‖ < 1 → (asanoContract b).eval t ≠ 0 := by
  -- From h at (0, 0): b.eval 0 0 = D ≠ 0.
  have h00 := h 0 0 (by simp) (by simp)
  simp only [Bilinear.eval_def, mul_zero, add_zero, zero_add] at h00
  -- The contraction at any t: Q(t) = A · t + D = 0 · t + D = D ≠ 0.
  intro t _ht
  simp [asanoContract_eval, hA, h00]

/-- **Polydisk-to-disk surjectivity for complex multiplication** (sub-lemma,
deferred). Any `c : ℂ` with `‖c‖ < 1` is the product `z · w` of two
complex numbers each strictly inside the unit disk.

This is the analytic core of Asano's lemma in the `A ≠ 0` branch.
Explicit witness: `z := c / Real.sqrt ‖c‖` (or `z = 0` if `c = 0`),
`w := (Real.sqrt ‖c‖ : ℂ)`. Then `z · w = c` (using
`Real.sqrt ‖c‖ ≠ 0` when `c ≠ 0`) and each factor has norm
`Real.sqrt ‖c‖ < 1`.

**Status**: stated only. Proof deferred to a follow-up step (needs
`Real.sqrt` + `Complex.norm` interop lemmas). Without this, the full
Asano main lemma `A ≠ 0` branch cannot be closed; the `A = 0` branch
is unaffected. -/
theorem polydisk_surj_mul_of_disk_lt_one (c : ℂ) (hc : ‖c‖ < 1) :
    ∃ z w : ℂ, ‖z‖ < 1 ∧ ‖w‖ < 1 ∧ z * w = c := by
  rcases eq_or_ne c 0 with hc0 | hc0
  · exact ⟨0, 0, by simp, by simp, by simp [hc0]⟩
  · have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc0
    have hsqrt_pos : 0 < Real.sqrt ‖c‖ := Real.sqrt_pos.mpr hpos
    have hsqrt_lt_one : Real.sqrt ‖c‖ < 1 := by
      have h1 : Real.sqrt ‖c‖ < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (norm_nonneg _) hc
      rwa [Real.sqrt_one] at h1
    have hsqrt_ne_C : (Real.sqrt ‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hsqrt_pos.ne'
    refine ⟨c / (Real.sqrt ‖c‖ : ℂ), (Real.sqrt ‖c‖ : ℂ), ?_, ?_, ?_⟩
    · -- ‖c / √‖c‖‖ = ‖c‖ / √‖c‖ = √‖c‖ < 1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos]
      -- Goal: ‖c‖ / Real.sqrt ‖c‖ < 1
      rw [div_lt_one hsqrt_pos]
      -- Goal: ‖c‖ < Real.sqrt ‖c‖
      -- Use ‖c‖ = √‖c‖ · √‖c‖, then √‖c‖ < 1 gives √‖c‖ · √‖c‖ < √‖c‖
      calc ‖c‖ = Real.sqrt ‖c‖ * Real.sqrt ‖c‖ :=
              (Real.mul_self_sqrt hpos.le).symm
        _ < 1 * Real.sqrt ‖c‖ := by
              exact mul_lt_mul_of_pos_right hsqrt_lt_one hsqrt_pos
        _ = Real.sqrt ‖c‖ := one_mul _
    · -- ‖√‖c‖‖ = √‖c‖ < 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos]
      exact hsqrt_lt_one
    · -- (c / √‖c‖) · √‖c‖ = c
      field_simp

/-- **Special case A ≠ 0, bilinear-only (B = C = 0)**: For
`p(z, w) = A·zw + D` with `A ≠ 0`, no zero in the open polydisk ⟹
no zero in the open disk for the contraction `Q(t) = A·t + D`.

The reduction: a zero of `Q` at `t₀ = -D/A` with `‖t₀‖ < 1` would,
via `polydisk_surj_mul_of_disk_lt_one`, give a `(z, w)` with
`‖z‖, ‖w‖ < 1` and `zw = t₀`. Then `p(z, w) = A·t₀ + D = A·t₀ - A·t₀ = 0`,
contradicting the polydisk hypothesis. -/
theorem asanoContract_no_zero_of_polydisk_no_zero_bilinearOnly
    (b : Bilinear ℂ) (_hA : b.A ≠ 0) (hB : b.B = 0) (hC : b.C = 0)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → b.eval z w ≠ 0) :
    ∀ t : ℂ, ‖t‖ < 1 → (asanoContract b).eval t ≠ 0 := by
  intro t ht heq
  -- Q(t) = A·t + D = 0, so D = -A·t.
  rw [asanoContract_eval] at heq
  have hD : b.D = -(b.A * t) := by linear_combination heq
  -- Find (z, w) with ‖z‖, ‖w‖ < 1 and z·w = t.
  obtain ⟨z, w, hz, hw, hzw⟩ := polydisk_surj_mul_of_disk_lt_one t ht
  -- Then p(z, w) = A·zw + D = A·t + (-A·t) = 0.
  have hp_zero : b.eval z w = 0 := by
    rw [Bilinear.eval_def, hB, hC, hzw, hD]
    ring
  -- Contradicts h.
  exact h z w hz hw hp_zero

/-! ## Asano main lemma (general case)

**Status (2026-06-02)**: full Asano main lemma proved via the
**elementary algebraic proof** suggested by deep-think — no spectral
theorem, no Grace's theorem, no complex contour integrals. Just
polynomial algebra + a 1D real quadratic + continuity.

The proof reduces to showing `‖A‖ ≤ ‖D‖`, from which `Q(t) = A·t + D`
has no root in the open disk (since `‖t‖ = ‖D‖/‖A‖ ≥ 1`).

The chain:
1. `‖D‖ ≥ ‖B‖` and `‖D‖ ≥ ‖C‖` (Step 1, immediate).
2. Pick an optimal phase `z₁` with `‖z₁‖ = 1` aligning `K = A·C̄ - B·D̄`.
3. Show the real quadratic `f(r) := (‖B‖² - ‖A‖²)·r² + (‖D‖² - ‖C‖²)
   - 2r·‖K‖` is `≥ 0` for `r ∈ [0, 1)` via the polydisk contradiction.
4. By continuity, `f(1) ≥ 0` — the **master inequality**
   `‖B‖² + ‖D‖² ≥ ‖A‖² + ‖C‖² + 2‖K‖`.
5. Case-split on `‖A‖·‖C‖` vs `‖B‖·‖D‖`; both cases contradict
   `‖A‖ > ‖D‖` (combined with Step 1 bounds).
-/

/-- **Step 1a of Asano's main lemma**: the polydisk hypothesis forces
`‖D‖ ≥ ‖B‖`. Proof: if `B = 0`, trivial. Otherwise `(z, w) = (-D/B, 0)`
has `‖z‖ = ‖D‖/‖B‖`; if this were `< 1` (i.e., `‖B‖ > ‖D‖`),
`(z, w) ∈ polydisk` and `p(z, w) = -D + D = 0`, contradicting the
polydisk hypothesis. -/
theorem norm_D_ge_norm_B (b : Bilinear ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → b.eval z w ≠ 0) :
    ‖b.B‖ ≤ ‖b.D‖ := by
  by_contra hlt
  push Not at hlt  -- hlt : ‖b.D‖ < ‖b.B‖
  -- Choose z₀ = -D/B; then ‖z₀‖ = ‖D‖/‖B‖ < 1.
  have hB_ne : b.B ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlt
    exact (not_lt_of_ge (norm_nonneg _)) hlt
  have hB_pos : 0 < ‖b.B‖ := norm_pos_iff.mpr hB_ne
  set z₀ : ℂ := -b.D / b.B with hz₀_def
  have hz_norm : ‖z₀‖ = ‖b.D‖ / ‖b.B‖ := by
    rw [hz₀_def, norm_div, norm_neg]
  have hz_lt : ‖z₀‖ < 1 := by
    rw [hz_norm]
    exact (div_lt_one hB_pos).mpr hlt
  have hw_lt : ‖(0 : ℂ)‖ < 1 := by simp
  have hp_zero : b.eval z₀ 0 = 0 := by
    simp [Bilinear.eval_def, hz₀_def]
    field_simp
    ring
  exact h z₀ 0 hz_lt hw_lt hp_zero

/-- **Step 1b of Asano's main lemma**: symmetric to `norm_D_ge_norm_B`.
The polydisk hypothesis forces `‖D‖ ≥ ‖C‖`. -/
theorem norm_D_ge_norm_C (b : Bilinear ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → b.eval z w ≠ 0) :
    ‖b.C‖ ≤ ‖b.D‖ := by
  by_contra hlt
  push Not at hlt
  have hC_ne : b.C ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlt
    exact (not_lt_of_ge (norm_nonneg _)) hlt
  have hC_pos : 0 < ‖b.C‖ := norm_pos_iff.mpr hC_ne
  set w₀ : ℂ := -b.D / b.C with hw₀_def
  have hw_norm : ‖w₀‖ = ‖b.D‖ / ‖b.C‖ := by
    rw [hw₀_def, norm_div, norm_neg]
  have hw_lt : ‖w₀‖ < 1 := by
    rw [hw_norm]
    exact (div_lt_one hC_pos).mpr hlt
  have hz_lt : ‖(0 : ℂ)‖ < 1 := by simp
  have hp_zero : b.eval 0 w₀ = 0 := by
    simp [Bilinear.eval_def, hw₀_def]
    field_simp
    ring
  exact h 0 w₀ hz_lt hw_lt hp_zero

/-! ## Steps 2-5: optimal phase and master inequality -/

/-- The "phase parameter" for Asano's lemma: `K := A·C̄ - B·D̄`.
The optimal phase `z₁` is chosen to align `K·z₁` with `‖K‖` on the
positive real axis. -/
noncomputable def asanoK (b : Bilinear ℂ) : ℂ :=
  b.A * (starRingEnd ℂ b.C) - b.B * (starRingEnd ℂ b.D)

/-- The optimal phase `z₁` (Step 2): a complex number with `‖z₁‖ = 1`
such that `Re(K · z₁) = ‖K‖`. If `K = 0`, take `z₁ = 1`; else take
`z₁ = K̄ / ‖K‖`. -/
noncomputable def asanoOptimalPhase (b : Bilinear ℂ) : ℂ :=
  if asanoK b = 0 then 1 else starRingEnd ℂ (asanoK b) / (‖asanoK b‖ : ℂ)

theorem asanoOptimalPhase_norm (b : Bilinear ℂ) :
    ‖asanoOptimalPhase b‖ = 1 := by
  unfold asanoOptimalPhase
  split_ifs with hK
  · simp
  · have hKpos : 0 < ‖asanoK b‖ := norm_pos_iff.mpr hK
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos,
      Complex.norm_conj, div_self hKpos.ne']

theorem asanoOptimalPhase_realign (b : Bilinear ℂ) :
    asanoK b * asanoOptimalPhase b = (‖asanoK b‖ : ℂ) := by
  unfold asanoOptimalPhase
  split_ifs with hK
  · simp [hK]
  · have hKpos : 0 < ‖asanoK b‖ := norm_pos_iff.mpr hK
    have hKne_C : (‖asanoK b‖ : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
    rw [mul_div_assoc', Complex.mul_conj]
    have heq : (Complex.normSq (asanoK b) : ℂ) = (‖asanoK b‖ : ℂ) * (‖asanoK b‖ : ℂ) := by
      have h : Complex.normSq (asanoK b) = ‖asanoK b‖ ^ 2 :=
        Complex.normSq_eq_norm_sq _
      rw [h]
      push_cast
      ring
    rw [heq]
    field_simp

/-- The 1D real quadratic in `r` from the Asano proof:
`f(r) := (‖B‖² - ‖A‖²)·r² + (‖D‖² - ‖C‖²) - 2r·‖K‖`. -/
noncomputable def asanoQuadratic (b : Bilinear ℂ) (r : ℝ) : ℝ :=
  (‖b.B‖^2 - ‖b.A‖^2) * r^2 + (‖b.D‖^2 - ‖b.C‖^2) - 2 * r * ‖asanoK b‖

/-! ### Steps 3-7 of Asano's main lemma -/

/-- **Step 3 of Asano's main lemma**: the optimal phase turns the
difference of two squared norms into the real quadratic `asanoQuadratic`. -/
theorem asanoQuadratic_eq_norm_sq_diff (b : Bilinear ℂ) (r : ℝ) :
    ‖b.B * (r : ℂ) * asanoOptimalPhase b + b.D‖^2
      - ‖b.A * (r : ℂ) * asanoOptimalPhase b + b.C‖^2
        = asanoQuadratic b r := by
  set z₁ : ℂ := asanoOptimalPhase b with hz₁_def
  let xB := b.B * (r : ℂ) * z₁
  let xA := b.A * (r : ℂ) * z₁
  have hz₁_norm : ‖z₁‖ = 1 := by
    rw [hz₁_def]
    exact asanoOptimalPhase_norm b
  have hrealign : asanoK b * z₁ = (‖asanoK b‖ : ℂ) := by
    rw [hz₁_def]
    exact asanoOptimalPhase_realign b
  have hBsq : Complex.normSq xB = ‖b.B‖^2 * r^2 := by
    rw [Complex.normSq_eq_norm_sq]
    dsimp [xB]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz₁_norm, mul_one]
    nlinarith [sq_abs r]
  have hAsq : Complex.normSq xA = ‖b.A‖^2 * r^2 := by
    rw [Complex.normSq_eq_norm_sq]
    dsimp [xA]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz₁_norm, mul_one]
    nlinarith [sq_abs r]
  have hDsq : Complex.normSq b.D = ‖b.D‖^2 := Complex.normSq_eq_norm_sq b.D
  have hCsq : Complex.normSq b.C = ‖b.C‖^2 := Complex.normSq_eq_norm_sq b.C
  have hcross :
      (xB * starRingEnd ℂ b.D).re - (xA * starRingEnd ℂ b.C).re =
        -r * ‖asanoK b‖ := by
    have hcomplex :
        xB * starRingEnd ℂ b.D - xA * starRingEnd ℂ b.C =
          -(r : ℂ) * (asanoK b * z₁) := by
      dsimp [xB, xA, asanoK]
      ring
    have h0 : (xB * starRingEnd ℂ b.D - xA * starRingEnd ℂ b.C).re =
        -r * ‖asanoK b‖ := by
      rw [hcomplex, hrealign]
      simp
    rw [Complex.sub_re] at h0
    exact h0
  change ‖xB + b.D‖^2 - ‖xA + b.C‖^2 = asanoQuadratic b r
  rw [← Complex.normSq_eq_norm_sq (xB + b.D),
    ← Complex.normSq_eq_norm_sq (xA + b.C)]
  rw [Complex.normSq_add, Complex.normSq_add]
  rw [hBsq, hAsq, hDsq, hCsq]
  unfold asanoQuadratic
  nlinarith

/-- **Step 4 of Asano's main lemma**: the quadratic is nonnegative on
`[0, 1)`, otherwise one can explicitly construct a zero in the open
polydisk. -/
theorem asanoQuadratic_nonneg_of_lt_one (b : Bilinear ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → b.eval z w ≠ 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ asanoQuadratic b r := by
  by_contra hnonneg
  have hquad_neg : asanoQuadratic b r < 0 := by linarith
  set z : ℂ := (r : ℂ) * asanoOptimalPhase b with hz_def
  have hz_norm : ‖z‖ = r := by
    rw [hz_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      asanoOptimalPhase_norm b, mul_one, abs_of_nonneg hr0]
  have hz_lt : ‖z‖ < 1 := by
    rw [hz_norm]
    exact hr1
  have hdiff := asanoQuadratic_eq_norm_sq_diff b r
  have hdiff_z :
      ‖b.B * z + b.D‖^2 - ‖b.A * z + b.C‖^2 = asanoQuadratic b r := by
    rw [hz_def]
    simpa [mul_assoc] using hdiff
  have hsquares : ‖b.B * z + b.D‖^2 < ‖b.A * z + b.C‖^2 := by
    nlinarith
  have hnorm_lt : ‖b.B * z + b.D‖ < ‖b.A * z + b.C‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquares
  have hden_ne : b.A * z + b.C ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hnorm_lt
    exact (not_lt_of_ge (norm_nonneg _)) hnorm_lt
  set w : ℂ := -(b.B * z + b.D) / (b.A * z + b.C) with hw_def
  have hw_lt : ‖w‖ < 1 := by
    rw [hw_def, norm_div, norm_neg]
    exact (div_lt_one (norm_pos_iff.mpr hden_ne)).mpr hnorm_lt
  have hp_zero : b.eval z w = 0 := by
    rw [Bilinear.eval_def, hw_def]
    field_simp [hden_ne]
    ring
  exact h z w hz_lt hw_lt hp_zero

/-- **Step 5 of Asano's main lemma**: by continuity, the nonnegativity of
`asanoQuadratic b` on `[0, 1)` extends to `r = 1`. -/
theorem asanoQuadratic_nonneg_at_one (b : Bilinear ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → b.eval z w ≠ 0) :
    0 ≤ asanoQuadratic b 1 := by
  let f : ℝ → ℝ := fun r => asanoQuadratic b r
  have hf_cont : Continuous f := by
    dsimp [f, asanoQuadratic]
    continuity
  have htend :
      Filter.Tendsto f (nhdsWithin (1 : ℝ) (Set.Ico 0 1)) (nhds (f 1)) :=
    (hf_cont.continuousWithinAt).tendsto
  have hnonneg_eventually :
      ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Ico 0 1), 0 ≤ f r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact asanoQuadratic_nonneg_of_lt_one b h hr.1 hr.2
  haveI : (nhdsWithin (1 : ℝ) (Set.Ico 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, by norm_num⟩
  exact ge_of_tendsto htend hnonneg_eventually

/-- Real arithmetic core of Step 6. This is the case split on
`a*c ≤ b*d` after the reverse triangle inequality has converted the
complex estimate into real inequalities. -/
private theorem asano_norm_A_le_norm_D_real {a b c d k : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b ≤ d) (hcd : c ≤ d)
    (hmaster : a^2 + c^2 + 2 * k ≤ b^2 + d^2)
    (hk : |a * c - b * d| ≤ k) :
    a ≤ d := by
  by_contra hnot
  have hda : d < a := by linarith
  by_cases hcase : a * c ≤ b * d
  · have habs : |a * c - b * d| = b * d - a * c := by
      rw [abs_of_nonpos (sub_nonpos.mpr hcase)]
      ring
    have hk' : b * d - a * c ≤ k := by rwa [← habs]
    have hsq : (a - c)^2 ≤ (d - b)^2 := by nlinarith
    have hdb_nonneg : 0 ≤ d - b := by linarith
    have hadc : a - c ≤ d - b := le_of_sq_le_sq hsq hdb_nonneg
    have hbc : b < c := by linarith
    have hcpos : 0 < c := by linarith
    have hdac : d * c < a * c := mul_lt_mul_of_pos_right hda hcpos
    have hbdc : b * d ≤ c * d := mul_le_mul_of_nonneg_right (le_of_lt hbc) hd
    have hbdac : b * d < a * c := by nlinarith
    exact (not_lt_of_ge hcase) hbdac
  · have hcase' : b * d < a * c := by nlinarith
    have habs : |a * c - b * d| = a * c - b * d := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hcase'))]
    have hk' : a * c - b * d ≤ k := by rwa [← habs]
    have hsq : (a + c)^2 ≤ (b + d)^2 := by nlinarith
    have hbd_nonneg : 0 ≤ b + d := by linarith
    have hacbd : a + c ≤ b + d := le_of_sq_le_sq hsq hbd_nonneg
    have hxd_le_y : a - d ≤ b - c := by linarith
    have hprod : (a - d) * c ≤ (b - c) * d := by
      have h1 : (a - d) * c ≤ (a - d) * d := by
        exact mul_le_mul_of_nonneg_left hcd (by linarith)
      have h2 : (a - d) * d ≤ (b - c) * d := by
        exact mul_le_mul_of_nonneg_right hxd_le_y hd
      linarith
    nlinarith

/-- Reverse triangle estimate for `asanoK`. -/
theorem asanoK_abs_norm_mul_sub_le (b : Bilinear ℂ) :
    |‖b.A‖ * ‖b.C‖ - ‖b.B‖ * ‖b.D‖| ≤ ‖asanoK b‖ := by
  simpa [asanoK, norm_mul, Complex.norm_conj] using
    (abs_norm_sub_norm_le (b.A * starRingEnd ℂ b.C) (b.B * starRingEnd ℂ b.D))

/-- **Step 6 of Asano's main lemma**: the preceding estimates force
`‖A‖ ≤ ‖D‖`. -/
theorem norm_A_le_norm_D_of_polydisk_no_zero (b : Bilinear ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → b.eval z w ≠ 0) :
    ‖b.A‖ ≤ ‖b.D‖ := by
  have hDB : ‖b.B‖ ≤ ‖b.D‖ := norm_D_ge_norm_B b h
  have hDC : ‖b.C‖ ≤ ‖b.D‖ := norm_D_ge_norm_C b h
  have hquad : 0 ≤ asanoQuadratic b 1 := asanoQuadratic_nonneg_at_one b h
  have hmaster :
      ‖b.A‖^2 + ‖b.C‖^2 + 2 * ‖asanoK b‖ ≤ ‖b.B‖^2 + ‖b.D‖^2 := by
    unfold asanoQuadratic at hquad
    nlinarith
  exact asano_norm_A_le_norm_D_real (norm_nonneg b.B) (norm_nonneg b.D)
    hDB hDC hmaster (asanoK_abs_norm_mul_sub_le b)

/-- **Asano's main lemma**: if a bilinear polynomial has no zero in the
open unit polydisk, then its Asano contraction has no zero in the open
unit disk. -/
theorem asanoContract_no_zero_of_polydisk_no_zero (b : Bilinear ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → b.eval z w ≠ 0) :
    ∀ t : ℂ, ‖t‖ < 1 → (asanoContract b).eval t ≠ 0 := by
  by_cases hA : b.A = 0
  · exact asanoContract_no_zero_of_polydisk_no_zero_A_zero b hA h
  · intro t ht hzero
    rw [asanoContract_eval] at hzero
    have hAD : ‖b.A‖ ≤ ‖b.D‖ := norm_A_le_norm_D_of_polydisk_no_zero b h
    have hApos : 0 < ‖b.A‖ := norm_pos_iff.mpr hA
    have hD : b.D = -(b.A * t) := by linear_combination hzero
    have hnormD : ‖b.D‖ = ‖b.A‖ * ‖t‖ := by
      rw [hD, norm_neg, norm_mul]
    have hone_le : 1 ≤ ‖t‖ := by
      rw [hnormD] at hAD
      nlinarith
    exact (not_lt_of_ge hone_le) ht

end Polynomial

/-!
## Multivariate single-edge Asano contraction

We lift the univariate Asano contraction to multivariate polynomials, so that
later we can iterate it edge-by-edge over a graph.

`embedUnivariate` injects a univariate polynomial over `MvPolynomial σ ℂ` into
`MvPolynomial (σ ⊕ Unit) ℂ` by sending coefficients via `rename Sum.inl` and the
formal variable to `X (Sum.inr ())`.

`applySingleAsanoContract` then applies the univariate Asano contraction to a
`Bilinear` over multivariate-polynomial coefficients and re-embeds the result.
-/
namespace MvPolynomial

open Polynomial

variable {σ : Type*}

/-- Embed a univariate polynomial over `MvPolynomial σ ℂ` into
`MvPolynomial (σ ⊕ Unit) ℂ`. -/
noncomputable def embedUnivariate (p : (MvPolynomial σ ℂ)[X]) :
    MvPolynomial (σ ⊕ Unit) ℂ :=
  Polynomial.eval₂ (MvPolynomial.rename (Sum.inl)).toRingHom
    (MvPolynomial.X (Sum.inr ())) p

/-- Apply the Asano contraction to a multivariate bilinear, then re-embed. -/
noncomputable def applySingleAsanoContract (b : Polynomial.Bilinear (MvPolynomial σ ℂ)) :
    MvPolynomial (σ ⊕ Unit) ℂ :=
  embedUnivariate (σ := σ) (Polynomial.asanoContract b)

/-- **Single-edge Asano contraction preserves polydisk zero-freeness.** Given a
multivariate `Bilinear` factor whose bilinear evaluation is zero-free over the
unit polydisk (in the σ-coordinates plus the two bilinear variables), the
contracted multivariate polynomial in `σ ⊕ Unit` is polydisk-zero-free. -/
theorem applySingleAsanoContract_preserves_zero_free
    (b : Polynomial.Bilinear (MvPolynomial σ ℂ))
    (h : ∀ x : σ → ℂ, (∀ i, ‖x i‖ < 1) →
      ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
        eval x (Polynomial.Bilinear.eval b (MvPolynomial.C z) (MvPolynomial.C w)) ≠ 0) :
    IsPolydiskZeroFree (applySingleAsanoContract (σ := σ) b) := by
  classical
  have hval : ∀ y : (σ ⊕ Unit) → ℂ, (∀ i, ‖y i‖ < 1) →
      eval y (applySingleAsanoContract (σ := σ) b) ≠ 0 := by
    intro y hy
    set x : σ → ℂ := fun i => y (Sum.inl i)
    have hx : ∀ i, ‖x i‖ < 1 := by intro i; simpa [x] using hy (Sum.inl i)
    set t : ℂ := y (Sum.inr ())
    have ht : ‖t‖ < 1 := by simpa [t] using hy (Sum.inr ())
    let bx : Polynomial.Bilinear ℂ :=
      { A := eval x b.A, B := eval x b.B, C := eval x b.C, D := eval x b.D }
    have hbx : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → bx.eval z w ≠ 0 := by
      intro z w hz hw
      have hzw := h x hx z w hz hw
      simpa [Polynomial.Bilinear.eval, eval_mul, eval_add, eval_C] using hzw
    have hzfree : (Polynomial.asanoContract bx).eval t ≠ 0 :=
      Polynomial.asanoContract_no_zero_of_polydisk_no_zero bx hbx t ht
    have hxeq : (fun i => y (Sum.inl i)) = (y ∘ Sum.inl) := rfl
    have key : eval y (applySingleAsanoContract (σ := σ) b) =
        (Polynomial.asanoContract bx).eval t := by
      unfold applySingleAsanoContract embedUnivariate Polynomial.asanoContract
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, eval_add, eval_mul, eval_X, eval_rename]
      show eval (y ∘ Sum.inl) b.A * y (Sum.inr ()) + eval (y ∘ Sum.inl) b.D
        = bx.A * t + bx.D
      rfl
    simpa [key] using hzfree
  have hne : applySingleAsanoContract (σ := σ) b ≠ 0 := by
    intro hzero
    let y0 : (σ ⊕ Unit) → ℂ := fun _ => 0
    have hy0 : ∀ i, ‖y0 i‖ < 1 := by intro i; simp [y0]
    have := hval y0 hy0
    simp [hzero] at this
  exact ⟨hne, hval⟩

end MvPolynomial

/-!
## Iterated Asano contractions at a fixed index set

For iteration across a list of edges, it is convenient to stay at a fixed
index set `σ` rather than growing `σ ⊕ Unit` at each step. We do so by
performing each single-edge contraction in-place: the freshly-created
univariate variable is immediately reinterpreted as the existing variable
`X u` for the designated vertex `u : σ`.

This section provides:

* `asanoContractInPlace` — single-edge contraction at fixed `σ`
* `asanoContractInPlace_preserves_zero_free` — preservation on the polydisk
* `iteratedAsano` — fold a list of `(vertex, bilinear)` steps to a product
* `iteratedAsano_isPolydiskZeroFree` — preservation over the whole fold
-/

namespace MvPolynomial

open Polynomial

variable {σ : Type*}

/-- Perform a single Asano contraction in-place at vertex `u : σ`.
Starting from a multivariate bilinear with coefficients in `MvPolynomial σ ℂ`,
contract it to a univariate, then interpret the univariate variable as `X u`.

This stays within `MvPolynomial σ ℂ` instead of enlarging the index set. -/
noncomputable def asanoContractInPlace (u : σ)
    (b : Polynomial.Bilinear (MvPolynomial σ ℂ)) :
    MvPolynomial σ ℂ :=
  -- Implemented by contracting, embedding to `σ ⊕ Unit`, then renaming the
  -- fresh slot back to `u`.
  let f : (σ ⊕ Unit) → σ := fun s => Sum.elim id (fun _ => u) s
  MvPolynomial.rename f (applySingleAsanoContract (σ := σ) b)

/-- In-place single-edge Asano contraction preserves polydisk zero-freeness. -/
theorem asanoContractInPlace_preserves_zero_free
    (u : σ) (b : Polynomial.Bilinear (MvPolynomial σ ℂ))
    (h : ∀ x : σ → ℂ, (∀ i, ‖x i‖ < 1) →
      ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
        eval x (Polynomial.Bilinear.eval b (MvPolynomial.C z) (MvPolynomial.C w)) ≠ 0) :
    IsPolydiskZeroFree (asanoContractInPlace (σ := σ) u b) := by
  classical
  -- Zero-freeness at `σ ⊕ Unit` from the single-edge theorem.
  have hSum : IsPolydiskZeroFree (applySingleAsanoContract (σ := σ) b) :=
    applySingleAsanoContract_preserves_zero_free (σ := σ) b h
  -- Show zero-freeness after merging the fresh slot into `u` by direct evaluation.
  -- Build the evaluation predicate for all `x` with coordinates in the open polydisk.
  have hval : ∀ x : σ → ℂ, (∀ i, ‖x i‖ < 1) →
      eval x (asanoContractInPlace (σ := σ) u b) ≠ 0 := by
    intro x hx
    -- Extend `x` to `σ ⊕ Unit` by sending the fresh slot to `x u`.
    let y : (σ ⊕ Unit) → ℂ := fun s => Sum.elim x (fun _ => x u) s
    have hy : ∀ i, ‖y i‖ < 1 := by
      intro i; cases i with
      | inl i => simpa [y] using hx i
      | inr _ => simpa [y] using hx u
    -- Evaluate through the `rename` performed in `asanoContractInPlace`.
    let f : (σ ⊕ Unit) → σ := fun s => Sum.elim id (fun _ => u) s
    have hrename : eval x (asanoContractInPlace (σ := σ) u b)
        = eval (x ∘ f) (applySingleAsanoContract (σ := σ) b) := by
      -- `eval_rename` works for arbitrary `f`.
      unfold asanoContractInPlace
      simpa using
        (MvPolynomial.eval_rename (k := f) (g := x)
          (p := applySingleAsanoContract (σ := σ) b))
    have hy_eq : y = x ∘ f := by
      funext s; cases s with
      | inl i => rfl
      | inr _ => rfl
    have : eval x (asanoContractInPlace (σ := σ) u b)
        = eval y (applySingleAsanoContract (σ := σ) b) := by
      simpa [hy_eq]
        using hrename
    -- Apply zero-freeness on `σ ⊕ Unit`.
    have hz : eval y (applySingleAsanoContract (σ := σ) b) ≠ 0 :=
      (hSum.2 y hy)
    simpa [this]
  -- Nonvanishing at the origin gives nonzeroness.
  have hne : asanoContractInPlace (σ := σ) u b ≠ 0 := by
    intro hzero
    let x0 : σ → ℂ := fun _ => 0
    have hx0 : ∀ i, ‖x0 i‖ < 1 := by intro i; simp [x0]
    have := hval x0 hx0
    simpa [hzero] using this
  exact ⟨hne, hval⟩

/-- Fold a list of `(vertex, bilinear)` steps into a product of in-place
Asano contractions. This is a **pure product**; no graph structure is used. -/
noncomputable def iteratedAsano
    (steps : List (σ × Polynomial.Bilinear (MvPolynomial σ ℂ))) :
    MvPolynomial σ ℂ :=
  steps.foldr (fun s acc => asanoContractInPlace (σ := σ) s.1 s.2 * acc) 1

/-- Iterated in-place Asano contractions preserve polydisk zero-freeness. -/
theorem iteratedAsano_isPolydiskZeroFree
    (steps : List (σ × Polynomial.Bilinear (MvPolynomial σ ℂ)))
    (h : ∀ s ∈ steps, ∀ x : σ → ℂ, (∀ i, ‖x i‖ < 1) →
      ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
        eval x (Polynomial.Bilinear.eval s.2 (MvPolynomial.C z) (MvPolynomial.C w)) ≠ 0) :
    IsPolydiskZeroFree (iteratedAsano (σ := σ) steps) := by
  classical
  -- Induct over the list of steps, using closure under multiplication.
  induction steps with
  | nil =>
      -- Base: 1 is polydisk-zero-free.
      refine ⟨?_, ?_⟩
      · -- `1 ≠ 0` in `MvPolynomial σ ℂ`.
        simp [iteratedAsano]
      · intro x hx; simp [iteratedAsano]
  | cons head tail ih =>
      -- Show zero-freeness for the head factor, then multiply by the inductive tail.
      have hhead : IsPolydiskZeroFree
          (asanoContractInPlace (σ := σ) head.1 head.2) := by
        refine asanoContractInPlace_preserves_zero_free (σ := σ) head.1 head.2 ?_
        intro x hx z w hz hw
        exact h ⟨head.1, head.2⟩ (by simp) x hx z w hz hw
      have htail : IsPolydiskZeroFree (iteratedAsano (σ := σ) tail) := by
        refine ih ?_
        intro s hs x hx z w hz hw
        exact h s (by simp [hs]) x hx z w hz hw
      -- Combine via multiplicative closure.
      simpa [iteratedAsano, List.foldr] using
        (IsPolydiskZeroFree.mul (σ := σ) hhead htail)

end MvPolynomial
