/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Asano contractions

The Asano contraction is an algebraic operation that takes a
multivariate polynomial bilinear in two distinguished variables and
replaces them with a single new variable, preserving zero-region
structure under specific hypotheses. Iterated over an Ising lattice,
this is the standard route to the Lee-Yang theorem.

## Main definitions (planned)

* `Polynomial.asanoContract` — for `p(z, w) = A z w + B z + C w + D`,
  produces the univariate polynomial `(A + B + C + D) t + (something)`.
  Multivariate generalization to a polynomial in `n` variables,
  contracting variables `i, j` to a single new variable.
* `Polynomial.iteratedAsano` — iteration **over `SimpleGraph V` with
  edge weighting `V → V → ℝ`** (ferromagnetic, non-negative coupling).
  Per the vet, this lives at the level of arbitrary finite simple
  graphs — *not* specialized to any specific lattice topology. The
  rectangular lattice and PBC torus are then trivial instances.

## Main theorems (planned)

* `Polynomial.asanoContract_preserves_zeroRegion` — Asano's main
  lemma: if `p` has its zeros outside the polydisk `D₁ × D₂`, then
  `asanoContract p` has zeros outside the related region.
* `Polynomial.iteratedAsano_NewmanClass` — graph-theoretic main
  theorem: for any finite simple graph `G` and non-negative edge
  weights, the iterated Asano contraction over `G` of `NewmanClass`-
  factors stays in `NewmanClass`. Proof by induction on the edge set.
* `Polynomial.iteratedAsano_no_pbc_obstruction` — documentation:
  periodic boundary conditions / cycles in `G` don't affect the
  conclusion. Asano operates edge-by-edge and the zero-free regions
  are preserved regardless of cycle structure.
* `Polynomial.leeYang_partitionFunction_ising` — application:
  the Ising partition function on an arbitrary finite graph is
  Lee-Yang, recovering the original 1952 result.

## References

* Asano (1970); Ruelle (1971); Lieb-Sokal (1981). See `README.md`.

## Status

**Stub.**
-/

import LeeYang.Polynomial.RealZeros

namespace Polynomial

-- (definitions to be added)

end Polynomial
