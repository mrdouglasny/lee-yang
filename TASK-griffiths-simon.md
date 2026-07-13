# TASK A3: Griffiths–Simon limit-passage bridge (inequality-first)

Self-contained. Repo: this one (`lee-yang`), Lean 4 + Mathlib. File: rewrite
`LeeYang/Measure/GriffithsSimon.lean` (currently a stub whose docstring still describes the
OLD Hurwitz/zero-tracking route — **discard that framing**). Build: `lake build`; iterate with
`lake env lean LeeYang/Measure/GriffithsSimon.lean`.

## Framing (why this task, and what is NOT in scope)

The revised **inequality-first** route (PLAN.md §"Phase 1-M REVISED") does NOT track zeros
through the Griffiths–Simon limit and does NOT need Hurwitz's theorem. It only needs Newman's
MGF inequality — proved per finite-Ising approximant in `Measure/NewmanPolynomial.lean`
(`newman_mgf_le_gaussian`) — to **pass through the weak limit** to the continuous-spin Wick
measure. This task formalizes that limit passage as a reusable bridge.

**In scope (this task):** the limit-passage theorem — given a bundle of GS-approximation data
(the construction's outputs, as hypotheses), Newman's Gaussian-MGF bound holds for the limit.
**NOT in scope (deferred, future work):** the *construction* itself — proving that a specific
`evenPolynomialWick c a P` measure IS a weak limit of Asano-rescaled Ising measures with these
convergence properties. That is the heavy measure-theory piece (Simon P(φ)₂ §VIII; Sylvester
1976); it is honestly deferred and enters this bridge only as the bundle's inputs.

## Deliverables (all theorems/defs; NO axioms, NO sorries)

### 1. The approximation bundle (MGF-level — the primary, closeable form)

```lean
/-- Griffiths–Simon approximation data for a target real measure, at the MGF level.
    The fields are the outputs a Griffiths–Simon construction provides:
    a sequence of approximant MGFs each satisfying Newman's Gaussian bound
    (from finite-Ising Lee–Yang), converging pointwise to the target MGF, with
    converging variances. -/
structure GriffithsSimonMGFData (mgf : ℝ → ℝ) (variance : ℝ) where
  approxMgf   : ℕ → ℝ → ℝ
  approxVar   : ℕ → ℝ
  /-- each approximant obeys Newman's bound (supplied by `newman_mgf_le_gaussian`) -/
  approx_le   : ∀ n t, approxMgf n t ≤ Real.exp (t ^ 2 * approxVar n / 2)
  /-- pointwise MGF convergence (the weak-limit consequence) -/
  mgf_tendsto : ∀ t, Filter.Tendsto (fun n => approxMgf n t) Filter.atTop (nhds (mgf t))
  /-- variance convergence -/
  var_tendsto : Filter.Tendsto approxVar Filter.atTop (nhds variance)
```

### 2. The limit-passage theorem (the heart — clean `le_of_tendsto`)

```lean
theorem newman_mgf_le_gaussian_of_griffithsSimon
    {mgf : ℝ → ℝ} {variance : ℝ} (h : GriffithsSimonMGFData mgf variance) (t : ℝ) :
    mgf t ≤ Real.exp (t ^ 2 * variance / 2)
```
Proof: `le_of_tendsto_of_tendsto'` (or `le_of_tendsto` / `ge_of_tendsto`) — LHS
`approxMgf n t → mgf t`, RHS `Real.exp (t^2 * approxVar n / 2) → Real.exp (t^2 * variance / 2)`
by continuity of `exp` and `approxVar n → variance` (compose `var_tendsto` with the continuous
map `v ↦ exp (t^2 * v / 2)` via `Filter.Tendsto.comp` / `Continuous.tendsto`), and the pointwise
`approx_le n t`. Standard `Filter.le_of_tendsto` pattern.

### 3. Bridge from the finite-Ising producer to the bundle's `approx_le` field

Show that the finite-Ising Lee–Yang MGF (from `Measure/IsingLeeYang.lean` +
`Measure/NewmanPolynomial.lean`, `newman_mgf_le_gaussian` via a
`PairedUnitCircleFactorization`) supplies the `approx_le` field: i.e. a constructor helper
`GriffithsSimonMGFData.of_paired` taking, per `n`, a `PairedUnitCircleFactorization (…) (approxMgf n) (approxVar n)` plus the two `tendsto` hypotheses, and producing the bundle. This
documents that `approx_le` is discharged, not assumed, once each approximant is a paired
factorization. (Keep it small — it is just packaging `newman_mgf_le_gaussian` into the field.)

### 4. The absolute-value / K=2 form (what pphi2 ultimately consumes)

```lean
theorem newman_absMgf_le_two_exp_of_griffithsSimon
    {mgf absMgf : ℝ → ℝ} {variance : ℝ}
    (h : GriffithsSimonMGFData mgf variance)
    (hmgf_even : ∀ t, mgf (-t) = mgf t)          -- even target (Z₂ symmetry)
    (habs : ∀ t, absMgf t ≤ mgf t + mgf (-t)) (t : ℝ) :
    absMgf t ≤ 2 * Real.exp (t ^ 2 * variance / 2)
```
Proof: from deliverable 2 at `t` and `-t`, `hmgf_even`, `habs`. Mirror
`newman_absMgf_le_two_exp` in `NewmanPolynomial.lean`.

## Optional stretch (only if the above lands with budget to spare)

Deliverable 2 assumes *pointwise MGF convergence* directly. The stronger, more
construction-faithful form derives it from **weak convergence + uniform integrability**: a
variant bundle carrying `weakConv : ∀ g bounded-continuous, ∫ g dμ_n → ∫ g dμ` and
`uniformExpBound : ∃ C, ∀ n, ∫ exp(2|t·x|) dμ_n ≤ C`, from which pointwise MGF convergence
follows by truncation + monotone convergence (the exact pattern in pphi2's
`torusInteracting_exponentialMomentBound`). If attempted, keep it a SEPARATE theorem feeding
`GriffithsSimonMGFData.mgf_tendsto`; do not block deliverables 1–4 on it. If it fights the
Mathlib weak-convergence API, STOP and report — deliverables 1–4 are the required core.

## Constraints
NO axioms, NO sorries. Mathlib style; update the file's module docstring to the inequality-first
framing (remove Hurwitz/zero-tracking; state that the *construction* is deferred and this file
provides the limit-passage bridge). `#print axioms` on deliverables 2 and 4 (expect bare trio).
Commit "Measure/GriffithsSimon: inequality-first limit-passage bridge (A3 core; GS construction
deferred as bundle inputs)", push to origin. Report: which deliverables closed, footprints,
whether the optional stretch was attempted.

---

## REVIEW (coordinator, 2026-07-14) — ACCEPTED (deliverables 1–4)

Commit `a999856`. Verified: `of_paired` discharges `approx_le` via `newman_mgf_le_gaussian`
(non-vacuous — the finite-Ising producer feeds the bundle); the limit-passage theorem is a real
`le_of_tendsto_of_tendsto'` + `exp` continuity; the K=2 form is correct. 0 sorries/axioms; bare
trio on deliverables 2 & 4. The Layer-A **limit-passage bridge is proof-complete**.

**What remains for full A3 (deferred, research-level — NOT Codex-tractable):** the Griffiths–
Simon *construction* — proving a concrete `evenPolynomialWick c a P` measure is a weak limit of
Asano-rescaled Ising measures satisfying the bundle's two `tendsto` hypotheses (Simon P(φ)₂
§VIII; Sylvester 1976; uniform sub-Gaussian control). This is the heavy measure theory; it
enters the bridge only as typed inputs. The optional weak-convergence/uniform-integrability
stretch (deriving `mgf_tendsto` from weak convergence) was not attempted and is the natural
next sub-step toward it.
