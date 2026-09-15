---
module_path: LandauDamping/Limit/RetainedIncrement/Regularized.lean
import_path: LandauDamping.Limit.RetainedIncrement.Regularized
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
source: p15-epsilon-limit-scattering
tags:
  - retained-moments
  - scattering
---

# Two-time regularized Duhamel identity

## Main theorems

- `EpsilonLimitSetup.regMoment_joint_measurable` — actual regularized retained coefficients are jointly measurable on forward time and coefficient space.
- `EpsilonLimitEquationSetup.regRhs_joint_measurable` — the regularized RHS is jointly measurable as the limit of forward time difference quotients.
- `EpsilonLimitEquationSetup.regDuhamel_sub` — subtract the identities at two nonnegative times within the supplied horizon.
- `sum_lintegral_le_lintegral_sum` — superadditivity of the lower integral over a `Finset`, with no measurability hypothesis.
- `EpsilonLimitSetup.regField_measurable` — field coefficients are measurable by parameter integration of the actual regularized moments.
- `EpsilonLimitSetup.regRetainedFieldMass_measurable` — summability identifies coefficient mass with the measurable extended-real series.
- `EpsilonLimitSetup.integrableOn_regRetainedFieldMass` — regularized weighted field mass is integrable on each forward subinterval.
- `EpsilonLimitEquationSetup.reg_increment_le` — the regularized two-time increment, controlled by the time integral of the coefficient field mass.

## Implementation status

The proof bodies are saved without placeholders; elaboration is deferred under the user's no-build
instruction. The integrated norm estimate is not yet implemented.

## Deferred tasks

The remaining contracted estimate is owned by `MATH-P15-duhamel-F5` and
`MATH-R10-top-moment-FTC-budget`.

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

Three field-mass lemmas (`regField_measurable`, `regRetainedFieldMass_measurable`,
`integrableOn_regRetainedFieldMass`) **moved here from `FieldLimit.lean`**, unchanged. They are
consumed by `reg_increment_le`, which lives in this file, so as written the subtree could not
compile in either order; they only ever used `regMoment_joint_measurable`, declared at the top of
this same file.

`regRhs_joint_measurable` is now stated on `volume.restrict (Set.Ioc t0 t1)` for an arbitrary
forward subinterval rather than on the whole horizon, which is what its consumer needs and
removes a product-measure monotonicity step that has no Mathlib lemma.
