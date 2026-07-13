# TASK A1: finite-Ising Lee–Yang — polydisk zero-freeness and the diagonal specialization

Self-contained. Repo: this one; Mathlib-only. Files: new `LeeYang/Measure/IsingLeeYang.lean`
(+ optionally `LeeYang/Examples/TwoSpin.lean`). Consumes the LANDED polynomial engine:
`IsPolydiskZeroFree` (`Polynomial/RealZeros.lean:242`), `Polynomial.Bilinear`
(`Polynomial/Asano.lean:75`), `asanoContractInPlace` (`:651`), `iteratedAsano` (`:713`),
`iteratedAsano_isPolydiskZeroFree` (`:719` — note its hypothesis: every step's bilinear must
be polydisk-nonvanishing as a `Bilinear (MvPolynomial σ ℂ)` evaluated at constants).

## Deliverables

1. `def isingPartitionMv` — the multivariate field-variable partition function of a finite
   ferromagnetic Ising system on a finite vertex type `σ` with edge weights
   `J : σ → σ → ℝ` (`0 ≤ J`, symmetric, finitely many edges as a `List (σ × σ)` or
   `Finset (Sym2 σ)`): each site contributes the single-spin factor `(z_x + 1/z_x)`-style —
   DESIGN NOTE: match the `iteratedAsano` shape: the engine builds
   `∏ single-site polynomials` then contracts edges; express the Ising Z as
   `iteratedAsano steps` for a suitable `steps` list where each edge's `Bilinear` is
   `A·zw + B·z + C·w + D` with `(A,B,C,D) = (e^{J}, e^{−J}, e^{−J}, e^{J})`-pattern (in the
   fugacity normalization where single-spin = `1 + z_x`… PIN THE CONVENTION in a module
   docstring FIRST, with the 1-spin and 2-spin cases computed by hand as `example`s —
   this is the historical sign-error entry point, per pphi2's Layer-A scoping).
2. `theorem isingPartitionMv_isPolydiskZeroFree` — for `0 ≤ J`: apply
   `iteratedAsano_isPolydiskZeroFree`; the per-step hypothesis reduces to the classical
   1-edge Lee–Yang check `‖e^{J}·zw + e^{−J}(z+w) + e^{J}‖ ≠ 0` on the open bidisk —
   prove it (`e^{J} ≥ e^{−J} > 0`; the standard estimate
   `|A·zw + D| ≥ A − A|z||w| > B|z| + C|w| ≥ |Bz + Cw|`-shaped — check it really closes
   with these coefficients: need `A(1−|z||w|) > B(|z|+|w|)`… at `|z|,|w| → 1` this DEGENERATES
   (equality at the boundary) — the OPEN polydisk saves it: strict inequalities; work the
   1-edge lemma carefully and report the exact inequality used).
3. `theorem diagonal_unitCircleRoots` — for integer weights `w : σ → ℕ` (not all zero): the
   one-variable specialization `Qz := isingPartitionMv` evaluated at `x i := z ^ (w i)`
   (as `Polynomial ℂ` via `MvPolynomial.eval₂`/`aeval` into `Polynomial ℂ`) has (i) no roots
   in the open unit disk (from 2: `|z| < 1 ⟹ ∀ i, |z^{w i}| < 1`… CAREFUL: `w i = 0` gives
   `z^0 = 1` NOT in the open disk — handle by the marginalization argument (pphi2 scoping
   §A1 vet: `z_x = 1` reduces to a smaller ferromagnetic system, still polydisk-zero-free) or
   simply require `∀ i, 0 < w i` in v1 and note the extension); (ii) real coefficients and
   reciprocal symmetry from the spin-flip involution; hence (iii) all roots on the unit
   circle. This produces EXACTLY the hypothesis of TASK-root-pairing.md's A2.5.
4. `LeeYang/Examples/TwoSpin.lean` — the 1-spin and 2-spin worked examples, PLUS the
   mixed-sign 2-spin counterexample from pphi2's Layer-A flag (M(t) = 1−p+p·cosh 2t violates
   Gaussian domination for p < 1/3) as a documented `example`/lemma — the reason the
   downstream statements carry `0 ≤ w`.

Constraints: NO axioms, NO sorries (deliverable 3's `w i = 0` case may be deferred with the
`0 < w i` hypothesis — report); `#print axioms` on 2 and 3 (expect bare trio). Commit
"Measure: finite-Ising Lee-Yang via iterated Asano + diagonal unit-circle specialization
(A1)", push to origin.

---

## REVIEW (coordinator, 2026-07-13) — ACCEPTED with one queued follow-up

Commits `b612bf4` (A2.5) + `52b246c` (A1) reviewed: zero sorries/axioms; main theorems at the
bare trio; the 1-edge bidisk nonvanishing landed as `isingEdgeBilinear_nonvanishing` feeding
`iteratedAsano_isPolydiskZeroFree` exactly per the pinned route; `0 < w` v1 scope accepted.

**Follow-up A1.5 (small):** `diagonal_unitCircleRoots` takes reciprocity (`hrecip : IsRoot z →
IsRoot z⁻¹`) as a hypothesis. Discharge it for the CONCRETE Ising object: prove
`isingDiagonal_reciprocal` — the diagonal specialization of `isingPartitionMv J edges` at
weights `w` satisfies the reciprocity, via the spin-flip involution (σ ↦ −σ ⟺ z_x ↦ 1/z_x up
to the palindromic monomial factor; algebraically: `z^{deg}·Q(1/z) = Q(z)` from the evenness
of the Ising weights under global flip). Then state the composed corollary
`isingDiagonal_leeYangCircle` (no reciprocity hypothesis). Also verify `Examples/TwoSpin.lean`
contains the mixed-sign counterexample documentation as tasked (spot-check pending).

## A1.5 REVIEW (coordinator, 2026-07-13) — ACCEPTED; chain complete

`5ed206e`: `isingDiagonal_reciprocal` proved; composed `isingDiagonal_leeYangCircle` at the
bare trio; TwoSpin counterexample confirmed FORMALIZED (`mixedSign_twoSpin_taylor_obstruction`).
The finite-Ising Lee–Yang → Newman chain (A2.1–A2.5 + A1 + A1.5) is proof-complete.
Remaining in Layer A: A3 (Griffiths–Simon limit passage — `Measure/GriffithsSimon.lean` is
still a skeleton; needs a statement-design pass per PLAN.md items 8–9 before dispatch) and
A4 (the pphi2 adapter, on the sign-restricted axiom).
