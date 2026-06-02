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

end Polynomial
