# TASK: `LeeYang/Measure/NewmanPolynomial.lean` (deliverables A2.1–A2.4)

Self-contained task for an implementation agent. Repo: this one (`lee-yang`), Lean 4 +
Mathlib (pin in `lean-toolchain` / `lakefile.toml`; Mathlib v4.30.0). Build: `lake build`
(iterate faster with `lake env lean LeeYang/Measure/NewmanPolynomial.lean`).
Context (optional reading): `PLAN.md` §"Phase 1-M REVISED (2026-07-12)"; the polynomial-side
engine in `LeeYang/Polynomial/{RealZeros,Asano}.lean` is complete but NOT needed here — this
file is elementary real analysis + finite probability, **Mathlib-only imports**.

## Deliverables (all theorems; NO axioms, NO sorries)

1. `newmanCoshFactor_le` — for all `x θ : ℝ` with `Real.cos θ ≠ 1`:
   `(Real.cosh x − Real.cos θ) / (1 − Real.cos θ) ≤ Real.exp (x^2 / (2*(1 − Real.cos θ)))`.
   Proof route: both sides are even entire functions of `x`; compare Taylor coefficients:
   LHS coefficient of `x^{2n}` (n ≥ 1) is `1/((1−cos θ)·(2n)!)`, RHS is
   `1/(2^n·n!·(1−cos θ)^n)`; the inequality per coefficient reduces to
   `(1−cos θ)^{n−1} ≤ (2n)!/(2^n·n!) = (2n−1)!!`, true since `1−cos θ ≤ 2` and
   `2^{n−1} ≤ (2n−1)!!`. In Lean, a cleaner elementary route may be: prove
   `cosh x ≤ cos θ + (1−cos θ)·exp(x²/(2(1−cos θ)))` directly via
   `Real.cosh_le_exp_half_sq`-style bounds (check Mathlib: `Real.cosh_sq`, `Real.cosh_le_exp`,
   `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`…): from `cosh x ≤ exp(x²/2)` (Mathlib has
   `Real.cosh_le_exp_half_sq`? — search; else prove via `Real.cosh_eq` + series or
   `1 + t ≤ exp t` tricks) one gets, with `c := 1−cos θ ∈ (0,2]`:
   `cosh x − 1 ≤ exp(x²/2) − 1 ≤ c·(exp(x²/(2c)) − 1)` — the last step from convexity in
   `1/c` (`exp(s·u) − 1 ≤ s·(exp u − 1)` for `s = c/… ` hmm — CAREFUL, direction: for
   `c ≤ 1` this needs the SUPERlinearity `exp(u) − 1 ≤ c(exp(u/c) −1)` for `c ≤ 1`, which
   is `(e^v−1)/v` increasing — provable via `Real.add_one_le_exp` and monotone-integral or
   the `div` monotonicity lemma `Real.exp_sub_one_div_lt`…; for `c ∈ (1,2]` bound
   `cosh x − 1 ≤ exp(x²/2) − 1 ≤ exp(x²/(2c))^{c} − 1`… if this fights, fall back to the
   direct even-power series comparison with `Real.cosh_eq_tsum`/`Real.exp_eq_tsum` and
   termwise `tsum_le_tsum`). Pick whichever closes; report the route.
2. `evenUnitCircleRoots_mgf_factorization` — setup: a finitely-supported even real random
   variable presented concretely: `n : ℕ`, values in `{-(n:ℤ)…n}` scaled by `1/q` (q : ℕ+),
   probability weights `p : ℤ → ℝ≥0` with support in `[-n, n]`, evenness `p (-j) = p j`,
   `∑ p = 1`. Its fugacity polynomial `Q : Polynomial ℝ := ∑_j p_j·X^{(j+n)}` (degree 2n).
   HYPOTHESIS: all complex roots of `Q` lie on the unit circle. CONCLUSION: pairing
   conjugate roots `e^{±iθ_k}` (k = 1..n), for all `t : ℝ`:
   `MGF(t) := ∑_j p_j·exp(t·j/q) = ∏_k (Real.cosh (t/q) − Real.cos (θ_k)) / (1 − Real.cos (θ_k))`
   and `Var := ∑_j p_j·(j/q)^2 = ∑_k (1/q^2)/(1 − Real.cos (θ_k))`.
   Formalization freedom: you may package the conclusion existentially
   (`∃ θ : Fin n → ℝ, (∀ k, Real.cos (θ k) ≠ 1) ∧ MGF-formula ∧ Var-formula`) — the θ's come
   from `Polynomial.roots` over ℂ, the pairing from real coefficients (roots closed under
   conjugation) and evenness (Q palindromic: `Q.reverse = Q` — derive from `p (-j) = p j`),
   `θ = 0` (root z = 1) excluded since `Q.eval 1 = ∑ p = 1 ≠ 0`. This is the meatiest
   deliverable — the root-pairing combinatorics over `Multiset ℂ`. If the multiset pairing
   fights badly, an acceptable weaker form: state the factorization as a hypothesis-shaped
   bridge (take the paired form as INPUT: `Q = C·∏ (X² − 2cos θ_k·X + 1)` given) and prove
   MGF/Var formulas from it — then deliverable 2' (the pairing itself) becomes a separate
   lemma you may leave for a follow-up IF you document precisely what remains. Report which.
3. `newman_mgf_le_gaussian` — combine 1+2: under 2's hypotheses,
   `MGF(t) ≤ Real.exp (t^2 · Var / 2)` for all `t`.
4. `newman_absMgf_le_two_exp` — evenness: `∑_j p_j·exp (|t·j/q|) ≤ 2·MGF(t) ≤ 2·exp(t²·Var/2)`
   for `t ≥ 0` (from `exp|x| ≤ exp x + exp (−x)` and MGF(t) = MGF(−t)).

## Constraints
- Mathlib-only imports; mathlib style (docstrings, ≤100 cols, naming conventions).
- NO `sorry`, NO `axiom`. If deliverable 2's full pairing is deferred per the escape hatch,
  the file still must compile sorry-free (the bridge form is a hypothesis, not a sorry).
- Commit message: "Measure/NewmanPolynomial: cosh-factor bound, unit-circle MGF
  factorization, Newman inequality (A2.1-A2.4)". Repo has NO git remote — commit locally only.
- Report: which routes closed, any deferred piece, `#print axioms` on deliverables 3 and 4.

---

## REVIEW (coordinator, 2026-07-13) — ACCEPTED, two follow-ups queued

Commit `4e85ba0` reviewed. Verdict: **faithful to the contract**, escape hatch used correctly.

- `newmanCoshFactor_le` proved (calculus/log-derivative route — route freedom was granted);
  deliverables 3–4 kernel-check to the bare trio ✓.
- `PairedUnitCircleFactorization n q mgf variance` is exactly the intended bridge: paired
  angles with `cos θ_k ≠ 1`, the MGF product formula, the variance sum. The abstract
  `absMgf ≤ mgf t + mgf (−t)` hypothesis on deliverable 4 is the right decoupling (pointwise
  `e^{|x|} ≤ e^x + e^{−x}` at the concrete probability level, dischargeable by the adapter
  that owns the weights).

**Follow-up A2.5 (the deferred pairing — standalone deliverable):** construct
`PairedUnitCircleFactorization` from the concrete data: even finitely-supported weights
`p : ℤ → ℝ≥0` (support ⊆ [−n, n], `p(−j) = p j`, `∑ p = 1`), fugacity polynomial
`Q = ∑ p_j·X^{j+n}`, hypothesis all complex roots of `Q` on the unit circle ⟹ the paired
angles exist (roots closed under conjugation from real coefficients; palindromy from
evenness; `z = 1` excluded by `Q.eval 1 = 1`), and MGF/variance formulas hold. `Multiset ℂ`
pairing combinatorics; Mathlib `Polynomial.roots` API.

**Follow-up A1 (pphi2 Layer-A chain):** the Ising/polydisk side must PRODUCE the
unit-circle-roots hypothesis of A2.5 (diagonal specialization of the polydisk-zero-free
partition function; `w_x ≥ 0`; reciprocal symmetry) — deliverables 5–7 of PLAN.md
§Phase 1-M. A2.5 + A1 together let the pphi2 adapter instantiate
`PairedUnitCircleFactorization` and consume `newman_mgf_le_gaussian`/`newman_absMgf_le_two_exp`.
