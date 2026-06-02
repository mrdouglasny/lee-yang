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
  simp only [Bilinear.eval_def, mul_zero, zero_mul, add_zero, zero_add] at h00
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
    (b : Bilinear ℂ) (hA : b.A ≠ 0) (hB : b.B = 0) (hC : b.C = 0)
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

**Status (2026-06-02)**: the general case is reduced to two proved
sub-cases (`A = 0`; `A ≠ 0` ∧ `B = C = 0`) and one open analytic
sub-case (`A ≠ 0` ∧ `(B, C) ≠ (0, 0)`).

The open case requires the full Asano 1970 argument: consider
`p(z, t₀/z)` as a Laurent polynomial in `z`, find a root `z₀` inside
the unit circle, and verify the corresponding `(z₀, t₀/z₀)` lies in
the polydisk. This needs Mathlib infrastructure for roots of bivariate
Laurent polynomials, beyond the scope of this commit.

Plan for the follow-up step: introduce the Laurent polynomial
`q(z) := z · p(z, t₀/z) = B·z² + (A·t₀ + D)·z + C·t₀ = B·z² + 0 + C·t₀`
(using `D = -A·t₀` from `Q(t₀) = 0`). For `B ≠ 0` (WLOG; the
symmetric case `B = 0, C ≠ 0` works by exchanging variables): `q` has
roots `z = ±√(-C·t₀/B)`, with `|z|² = |C|·|t₀|/|B|`. Pair with
`w₀ = t₀/z₀` giving `|w₀|² = |B|·|t₀|/|C|`. Then `|z₀|·|w₀| = |t₀| < 1`,
so at least one of `|z₀|, |w₀|` is `< 1`; the other can be made `< 1`
by an `(α z, w/α)` rescaling (which preserves `zw = t₀` and the
polydisk membership when chosen appropriately). The detailed
verification is the missing analytic step.

Once this lands, the master theorem `asanoContract_no_zero_of_polydisk_no_zero`
will compose the three cases via `rcases` on `b.A = 0` and
`(b.B, b.C) = (0, 0)`. -/

end Polynomial
