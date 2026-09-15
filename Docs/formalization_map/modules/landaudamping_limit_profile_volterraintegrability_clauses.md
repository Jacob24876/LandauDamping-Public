---
module_path: LandauDamping/Limit/Profile/VolterraIntegrability/Clauses.lean
import_path: LandauDamping.Limit.Profile.VolterraIntegrability.Clauses
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
tags:
  - landau-damping
  - p22
  - volterra
  - integrability
  - fubini
---

# `LandauDamping/Limit/Profile/VolterraIntegrability/Clauses.lean`

P22 **Layer E item E3, part 3**: the two integrability engines that discharge all eight of
`Limit.volterra_hprofile_of_solution`'s named hypotheses.

## Main theorems

- `integrable_thetaepsHeat_shift_mul` — the **fibre** engine: `Theta_eps(w - .)` is a translate of
  a unit-mass kernel, so a Gaussian against any measurable, uniformly bounded fibre is integrable
  on `R^d`. No decay of the second factor is used.
- `integrable_prod_thetaepsHeat_mul` — the **Fubini** engine: the same majorant on
  `R^d x (0, t]`, where the time leg contributes only a constant and the window has finite measure.

## Mathematical role

Every one of the eight clauses is an integral of `Theta_eps(t.k - xi)` against something bounded on
the window, so exactly two lemmas do all the work and the headline module is bookkeeping over them.
The `s`-side clauses (`hbgt`, `hnlt`) and the `xi`-side clause `hi2` are then the Fubini clause's
own partial integrals (`MeasureTheory.Integrable.integral_prod_right` and `.integral_prod_left`),
which is why no separate domination argument is needed for either.

**Both engines take `Measurable`, not `Continuous`, integrands.** They were landed with
`Continuous` at P22 item E3, whose call sites are the two terms of `eq:reg-profile` and their sum;
P23 item I2 feeds them the region-indicator halves of the same integrand (`Density.indHL`,
`Density.indNotHL`), which are indicators of an open set and are measurable only.
`MeasureTheory.Integrable.mono'` never wanted more than measurability, so the hypothesis was
weakened in place — a strict generalization, with all six call sites re-pointed by appending
`.measurable` — rather than duplicated in a second pair of engines.
`DEC-P23-gaussian-engines-measurable` records the edit.

## Downstream users

`LandauDamping/Limit/Profile/VolterraIntegrability.lean`,
`LandauDamping/Limit/GlobalData/VoltSplit.lean`.

## Compatibility notes

- **The blueprint's `MeasureTheory.Integrable.prod_mul` is not a Mathlib name.** The lemma is
  `MeasureTheory.Integrable.mul_prod`. Recorded on
  `DEC-P22-volterra-integrability-needs-E6`.
- The Fubini engine takes its integrand in **time-first** order `F s xi` even though the product
  measure is `xi`-first: the single `Prod.swap` is done inside the engine, where `F` is an opaque
  variable. Doing it at the call site instead made the elaborator whnf `regQuad` through `Seps`,
  `shearDot` and its `tsum`, and exhausted a 10x heartbeat budget (measured, P22 E3).
- The window hypothesis is `forall s in Ioc 0 t`, not `forall s`, because the barrier's budget is
  graded by the horizon. Transporting an `Ioc`-only bound onto a product measure needs
  `MeasureTheory.Measure.prod_restrict`
  (`mu.prod (nu.restrict I) = (mu.prod nu).restrict (univ x^s I)`); the rewrite is done here once,
  so that no consumer meets it.
- Both statements are unconditional in `t`: at `t <= 0` the window `Ioc 0 t` is empty and the
  Fubini engine degenerates harmlessly.

## Deferred tasks

None.
