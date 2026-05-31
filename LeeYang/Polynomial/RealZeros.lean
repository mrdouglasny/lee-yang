/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Lee-Yang polynomial classes

Polynomials whose complex zeros are confined to a prescribed region:
the unit circle (original Lee-Yang), the real line, or the imaginary
axis / closed half-planes (Newman class, Hurwitz class).

This file is the foundation: definitions + the basic closure properties
(multiplication, scaling, complex conjugation). The Asano contractions
that prove products of Ising-class single-site factors stay Lee-Yang
live in `LeeYang/Polynomial/Asano.lean`.

## Main definitions (planned, not yet proved)

**Primary class**: `NewmanClass` (zeros on the imaginary axis) is the
one consumed by `LeeYang/Measure/Newman.lean` and pphi2. We **lead
with this** to minimize Cayley-Möbius bookkeeping (the vet flagged
this as a Mathlib-bordering risk).

* `Polynomial.NewmanClass p` — primary: `p : ℂ[X]` has all zeros on
  the imaginary axis.
* `Polynomial.RealZeros p` — bridge: `p : ℝ[X]` has all zeros real
  (`iy ↦ x` substitution from `NewmanClass`).
* `Polynomial.LeeYangCircle p` — derived view: `p : ℂ[X]` has all zeros
  on `{|z| = 1}`, obtained from `NewmanClass` via Cayley transform.
  Defined only where downstream needs it.

## Main theorems (planned)

* Closure of `NewmanClass` under multiplication, scaling, complex
  conjugation, derivative (for the latter: zeros of `p'` interlace
  zeros of `p`, classical for real-zero polynomials).
* Bridge `Polynomial.RealZeros ↔ Polynomial.NewmanClass` via the
  `iy ↦ x` substitution.
* Cayley connection to `Polynomial.LeeYangCircle` — built only where
  it adds value (i.e., when stating the original 1952 Lee-Yang
  theorem result; not needed for Newman MGF).

## References

* Lee-Yang (1952); Asano (1970); Ruelle (1971); Lieb-Sokal (1981);
  Newman (1974). See `README.md` for full citations.

## Status

**Stub.** Definitions and theorem signatures will be added incrementally.
-/

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Polynomial

-- (definitions to be added)

end Polynomial
