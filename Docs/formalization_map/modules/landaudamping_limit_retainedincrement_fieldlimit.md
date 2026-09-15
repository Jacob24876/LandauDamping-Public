---
module_path: LandauDamping/Limit/RetainedIncrement/FieldLimit.lean
import_path: LandauDamping.Limit.RetainedIncrement.FieldLimit
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
source: p15-epsilon-limit-scattering
tags:
  - retained-moments
  - field-decay
---

# Coefficient field mass and radius drop

## Main definitions

- `retainedEnvelopeConst` — the explicit coefficient-to-physical normalization factor.

## Main theorems

- `dist_complex_ofReal` — the real-to-complex embedding preserves distance (absent from Mathlib under any name).
- `EpsilonLimitSetup.tendstoUniformlyOn_retainedFieldMass` — the actual coefficient field mass converges uniformly on a fixed horizon.
- `EpsilonLimitSetup.retainedFieldMass_measurable` — the limiting mass is measurable by pointwise convergence.
- `EpsilonLimitSetup.integrableOn_retainedFieldMass` — the limiting weighted field mass is integrable on each forward subinterval.
- `EpsilonLimitSetup.tendsto_integral_retainedFieldMass` — uniform field-mass convergence gives convergence of the scalar time integrals.
- `retainedFieldMass_le_stream_decay` — the punctured-density decay estimate without assuming a scattering bundle.
- `retainedEnvelopeConst_nonneg` — the envelope constant is nonnegative for nonnegative input bounds.

## Implementation status

Saved source proof bodies without placeholders; elaboration is deferred by user instruction.
The scalar field-mass time-integral passage is implemented in source, awaiting elaboration.

## Deferred tasks

`MATH-R10-top-moment-FTC-budget` and `MATH-P15-duhamel-F5` own the remaining contracted
increment estimate in `_formalization/r10_retained_evolution_followup.blueprint.md`.

## Compatibility notes (R10 repair, 2026-09-10)

This file did not compile until this packet. It had been written under an explicit prior
deferral of build-checking (its own module docstring said so) and had drifted out of sync with
renamed API. The repairs were mechanical and changed no statement's mathematical content: a
missing `LandauDamping.Limit.Existence.Duhamel` import (five `Unknown identifier regProfileRhs`
errors), two missing `open scoped` lines (`ENNReal`, `Topology` -- these were *parse* errors),
`Finset.aestronglyMeasurable_sum` in place of `Limit.aestronglyMeasurable_coeffFinsetSum`,
`RegClass.hq0` misprojected as `RegClass.hq`, several `Finset.single_le_sum` calls whose summand
the elaborator could not guess from the folded `Limit.retainedSobNorm`, and a file-level layering
inversion (three field-mass lemmas stood downstream of their only consumer). See
`HYG-R10-retainedincrement-does-not-build`, closed by this packet.

Three field-mass lemmas moved **out** of this file to `Regularized.lean` (see that page): they
were consumed one file upstream, so the subtree could not compile as written.
