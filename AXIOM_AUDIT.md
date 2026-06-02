# lee-yang — Axiom audit

This document records the textbook axioms introduced in this repo, per
the [audit format](https://github.com/mrdouglasny/.claude-config) used
across the formalization projects (`Sources` column codes: `DT` =
deep-think Gemini, `GR` = Gemini review, `LP` = literature proof with
page number, `SA` = self-audit, `PR` = peer review).

## Status

**Current count: 0 axioms** (as of 2026-06-02, commit `d66ddf3`,
branch `main`).

The polynomial side of Phase 1 (`Polynomial/RealZeros.lean`,
`Polynomial/Asano.lean`) is fully constructive: every declaration is
either a `def` or a `theorem` proved from Mathlib + the file's own
preceding lemmas. No `axiom` declarations have been introduced.

## Audit table

| Axiom | File:Line | Rating | Sources | Notes |
|-------|-----------|--------|---------|-------|
| _(none yet)_ | — | — | — | — |

## Discharge plan docs

None yet. If future axioms are introduced (e.g. when wiring the
Cayley-Möbius bridge, or stating Newman's MGF inequality before its
proof is in place), they will be paired with a `docs/<axiom-name>.md`
discharge plan and a row in this table.

## Refresh discipline

This file is updated **in the same commit** that adds, removes, or
rewrites an `axiom`. Count discrepancies between this file and
`scripts/count_axioms.sh` (if added) constitute a CI-blockable error.
