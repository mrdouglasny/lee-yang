/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael R. Douglas
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic

/-!
# Lee-Yang polynomial classes

Polynomials whose complex zeros are confined to a prescribed region.
**Primary class**: `NewmanClass` (zeros on the imaginary axis), since
this is the class consumed by Newman's MGF inequality and the pphi2
discharge architecture. Derived classes (`RealZeros`, `LeeYangCircle`)
are bridged via affine and Möbius transforms in later files.

## Conventions

* All "classes" exclude the zero polynomial: `0` has every complex
  number as a root (vacuously), so its membership in a zero-region
  class would be vacuously true but also useless. Excluding `0`
  matches the standard convention in stability theory.

* Closures (under multiplication, scaling, etc.) carry the nonzero
  condition with them.

## Main definitions

* `Polynomial.NewmanClass p` — `p : ℂ[X]` is nonzero and every complex
  root has real part zero (i.e., lies on the imaginary axis). This is
  the class consumed by the Newman MGF inequality.
* `Polynomial.RealZeros p` — `p : ℝ[X]` is nonzero and every complex
  root (after coercion via `Polynomial.map`) has imaginary part zero
  (i.e., is real). Bridge: real-zero polynomials over `ℝ` correspond
  to `NewmanClass` over `ℂ` via the substitution `iy ↦ x` (built in
  a later file).
* `Polynomial.LeeYangCircle p` — `p : ℂ[X]` is nonzero and every
  complex root has unit modulus. Defined as a derived view; the
  Cayley-Möbius bridge to `NewmanClass` lives in a later file.

## Main theorems (this file)

* `Polynomial.NewmanClass.ne_zero` — extracts the nonzero hypothesis.
* `Polynomial.NewmanClass.isRoot_imp` — the membership characterization.
* `Polynomial.NewmanClass.mul` — closure under multiplication: if
  `NewmanClass p` and `NewmanClass q`, then `NewmanClass (p * q)`.
* `Polynomial.NewmanClass.const_mul` — closure under scaling by a
  nonzero complex.

## Planned (later in Phase 1)

* `Polynomial.NewmanClass.map_starRingEnd` — closure under coefficient
  complex-conjugation. Follows from the fact that
  `(p.map (starRingEnd ℂ)).roots = p.roots.map star` for `p ≠ 0`, plus
  that the imaginary axis is closed under conjugation. Deferred until
  the `roots_map` framing is wired in.

## References

* C. M. Newman, *Inequalities for Ising models and field theories
  which obey the Lee-Yang theorem*, Comm. Math. Phys. 41 (1975), 1–9.
* J. Borcea and P. Brändén, *The Lee-Yang and Pólya-Schur programs.
  I. Linear operators preserving stability*, Invent. Math. 177
  (2009), 541–569.
-/

open Complex

namespace Polynomial

/-! ## Newman class -/

/-- A polynomial `p : ℂ[X]` is in the **Newman class** when it is
nonzero and every complex root has real part zero — i.e., all roots
lie on the imaginary axis.

This is the class on which Newman's MGF inequality (Comm. Math.
Phys. 41 (1975), Thm 3) applies: for a real-Borel probability
measure `μ` whose characteristic function extends to an entire
function in the Newman class, the moment-generating function is
dominated by the Gaussian with the same variance. -/
def NewmanClass (p : ℂ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, p.IsRoot z → z.re = 0

namespace NewmanClass

/-- A polynomial in the Newman class is nonzero. -/
theorem ne_zero {p : ℂ[X]} (hp : p.NewmanClass) : p ≠ 0 := hp.1

/-- A root of a Newman-class polynomial has real part zero. -/
theorem re_eq_zero_of_isRoot {p : ℂ[X]} (hp : p.NewmanClass) {z : ℂ}
    (hz : p.IsRoot z) : z.re = 0 := hp.2 z hz

/-- Equivalent formulation: a polynomial is in the Newman class iff it
is nonzero and every member of the `roots` multiset has real part zero. -/
theorem iff_roots {p : ℂ[X]} :
    p.NewmanClass ↔ p ≠ 0 ∧ ∀ z ∈ p.roots, z.re = 0 := by
  refine ⟨fun ⟨hne, h⟩ => ⟨hne, fun z hz => h z ?_⟩,
          fun ⟨hne, h⟩ => ⟨hne, fun z hz => h z ?_⟩⟩
  · exact (mem_roots hne).mp hz
  · exact (mem_roots hne).mpr hz

/-- **Closure under multiplication.** The Newman class is closed under
products: if `p` and `q` both have only imaginary-axis roots, so does
`p * q`. Uses `mul_eq_zero` over the integral domain `ℂ` to split a
root of the product as a root of one factor. -/
theorem mul {p q : ℂ[X]} (hp : p.NewmanClass) (hq : q.NewmanClass) :
    (p * q).NewmanClass := by
  refine ⟨mul_ne_zero hp.ne_zero hq.ne_zero, fun z hz => ?_⟩
  -- IsRoot (p * q) z iff eval z p = 0 ∨ eval z q = 0
  rw [IsRoot, eval_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact hp.re_eq_zero_of_isRoot h
  · exact hq.re_eq_zero_of_isRoot h

/-- **Closure under scaling by a nonzero constant.** Multiplying a
Newman-class polynomial by a nonzero scalar preserves membership
(the roots are unchanged). -/
theorem const_mul {p : ℂ[X]} (hp : p.NewmanClass) {c : ℂ} (hc : c ≠ 0) :
    (C c * p).NewmanClass := by
  refine ⟨mul_ne_zero (by simpa [C_eq_zero] using hc) hp.ne_zero, fun z hz => ?_⟩
  rw [IsRoot, eval_mul, eval_C, mul_eq_zero] at hz
  rcases hz with h | h
  · exact absurd h hc
  · exact hp.re_eq_zero_of_isRoot h

/-- **Closure under coefficient complex-conjugation.** If `p` is in the
Newman class, so is `p.map (starRingEnd ℂ)`. Key identity:
`(p.map conj).eval z = star (p.eval (star z))`. Then a root `z` of
`p.map conj` gives that `star z` is a root of `p`, so `(star z).re = 0`,
and since `(star z).re = z.re` (real part is invariant under conjugation),
`z.re = 0`. -/
theorem map_starRingEnd {p : ℂ[X]} (hp : p.NewmanClass) :
    (p.map (starRingEnd ℂ)).NewmanClass := by
  refine ⟨?_, fun z hz => ?_⟩
  · -- Star ring end is injective (involution), so map preserves nonzero.
    rw [Ne, Polynomial.map_eq_zero_iff (starRingEnd ℂ).injective]
    exact hp.ne_zero
  · -- Key identity: (p.map conj).eval z = conj (p.eval (conj z)).
    have heval : (p.map (starRingEnd ℂ)).eval z = star (p.eval (star z)) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
        Polynomial.sum_def, Polynomial.sum_def, star_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [star_mul, star_pow, mul_comm]
    rw [IsRoot, heval, star_eq_zero] at hz
    -- So star z is a root of p, hence (star z).re = 0, but (star z).re = z.re.
    have h := hp.re_eq_zero_of_isRoot hz
    rwa [Complex.star_def, Complex.conj_re] at h

end NewmanClass

/-! ## Real-zero polynomials (bridge to Newman class) -/

/-- A polynomial `p : ℝ[X]` has **real zeros** when it is nonzero and
every complex root (after coercion `p.map Complex.ofReal`) has imaginary
part zero — i.e., is real. This is the natural ℝ-coefficient analogue
of the Newman class: real-zero polynomials over `ℝ` correspond to
Newman-class polynomials over `ℂ` via the affine substitution
`y ↦ iy` (built in a later file).

The Wronskian (Hermite-Kakeya / Heilmann-Lieb) characterization of
this class is the classical workhorse of interlacing-roots theory. -/
def RealZeros (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0

namespace RealZeros

/-- A real-zero polynomial is nonzero. -/
theorem ne_zero {p : ℝ[X]} (hp : p.RealZeros) : p ≠ 0 := hp.1

/-- A complex root of (the complexification of) a real-zero polynomial
has imaginary part zero. -/
theorem im_eq_zero_of_isRoot {p : ℝ[X]} (hp : p.RealZeros) {z : ℂ}
    (hz : (p.map (algebraMap ℝ ℂ)).IsRoot z) : z.im = 0 := hp.2 z hz

/-- **Closure under multiplication.** -/
theorem mul {p q : ℝ[X]} (hp : p.RealZeros) (hq : q.RealZeros) :
    (p * q).RealZeros := by
  refine ⟨mul_ne_zero hp.ne_zero hq.ne_zero, fun z hz => ?_⟩
  rw [Polynomial.map_mul] at hz
  rw [IsRoot, eval_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact hp.im_eq_zero_of_isRoot h
  · exact hq.im_eq_zero_of_isRoot h

/-- **Closure under scaling by a nonzero real constant.** -/
theorem const_mul {p : ℝ[X]} (hp : p.RealZeros) {c : ℝ} (hc : c ≠ 0) :
    (C c * p).RealZeros := by
  refine ⟨mul_ne_zero (by simpa [C_eq_zero] using hc) hp.ne_zero, fun z hz => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C] at hz
  rw [IsRoot, eval_mul, eval_C, mul_eq_zero] at hz
  rcases hz with h | h
  · -- h : algebraMap ℝ ℂ c = 0, but algebraMap is injective and c ≠ 0
    exact absurd ((map_eq_zero (algebraMap ℝ ℂ)).mp h) hc
  · exact hp.im_eq_zero_of_isRoot h

end RealZeros

/-! ## Lee-Yang circle (the original Lee-Yang theorem)

The Lee-Yang circle class — polynomials with all roots on the unit
circle — is the original (1952) Lee-Yang theorem's conclusion for
ferromagnetic Ising partition functions. We define it as a thin
predicate; the Cayley-Möbius bridge to the Newman class via
`z ↦ (z - 1)/(z + 1)` (mapping the unit circle to the imaginary
axis) lives in a later file. -/

/-- A polynomial `p : ℂ[X]` is in the **Lee-Yang circle class** when
it is nonzero and every complex root has unit modulus. Classical
Lee-Yang (1952): the partition function of the ferromagnetic Ising
model in the fugacity variable is in this class. -/
def LeeYangCircle (p : ℂ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, p.IsRoot z → ‖z‖ = 1

end Polynomial
