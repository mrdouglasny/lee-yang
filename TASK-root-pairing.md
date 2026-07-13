# TASK A2.5: root pairing — construct `PairedUnitCircleFactorization` from polynomial data

Self-contained follow-up to `TASK-newman-polynomial.md` (see its REVIEW section). Repo: this
one. Mathlib-only. File: extend `LeeYang/Measure/NewmanPolynomial.lean` or a new
`LeeYang/Measure/RootPairing.lean` (your choice; report).

## Deliverable

`theorem pairedUnitCircleFactorization_of_unitCircleRoots` — INPUT: `n : ℕ`, `q : ℕ+`,
weights `p : ℤ → ℝ` with `0 ≤ p`, support ⊆ `Icc (−n) n`, evenness `p (−j) = p j`,
normalization `∑ j in Icc (−n) n, p j = 1`, and strict positivity at the endpoints
`p n ≠ 0` OR (cleaner) a degree hypothesis making `Q` have exact degree `2n` where
`Q : Polynomial ℝ := ∑ j in Icc (−n) n, Polynomial.C (p j) * X ^ ((j + n).toNat)`;
HYPOTHESIS: every root of `Q.map (algebraMap ℝ ℂ)` has norm 1.
OUTPUT: `PairedUnitCircleFactorization n q (fun t => ∑ j in Icc (−n) n, p j * Real.exp (t * j / q)) (∑ j in Icc (−n) n, p j * (j / q : ℝ)^2)`.

## Proof route (pinned; deviations in plumbing only)

1. Real coefficients ⟹ the root multiset over ℂ is conjugation-closed
   (`Polynomial.roots_map`-adjacent API; `Polynomial.aroots`).
2. Evenness `p(−j) = p j` ⟹ `Q` is palindromic: `Q.reverse = Q` ⟹ roots closed under
   `z ↦ z⁻¹`; combined with `|z| = 1`, `z⁻¹ = conj z` — consistent pairing.
3. `z = 1` is not a root (`Q.eval 1 = ∑ p = 1 ≠ 0`); `z = −1` roots have even multiplicity
   (palindromy + degree parity; if this fights, handle `θ = π` as its own allowed angle —
   `cos π = −1 ≠ 1` so it is admissible in the structure).
4. MGF factorization: `MGF(t) = e^{−n·t/q}·Q.eval (e^{t/q}) = ∏_roots (…)` normalized —
   pair conjugate roots `e^{±iθ_k}` into `newmanCoshFactor (t/q) θ_k` (match the landed
   definition), using `Q.eval 1 = 1` for the normalization
   `∏ (1 − cos θ_k)`-denominators.
5. Variance formula: `Var = (d²/dt²) log MGF |₀` — avoid calculus: differentiate the FINITE
   sum directly (`Var = ∑ p_j (j/q)²` is the definition) and identify with
   `∑ 1/(q²(1−cos θ_k))` via the second-derivative-at-0 of the product formula evaluated
   algebraically (each cosh factor contributes `1/(q²(1−cos θ))` — expand `cosh` to second
   order; formalize as: both sides equal the `t²`-coefficient of the (polynomial-in-`e^{t/q}`)
   MGF — or prove by two-sided induction on the factor list. Pick the least-plumbing route;
   report).

Constraints: NO axioms, NO sorries; mathlib style; `#print axioms` on the deliverable
(expect bare trio). Commit "Measure: root pairing — PairedUnitCircleFactorization from
unit-circle roots (A2.5)", push to origin.
