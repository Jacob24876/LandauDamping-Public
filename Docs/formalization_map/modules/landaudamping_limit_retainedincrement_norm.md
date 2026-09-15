---
module_path: LandauDamping/Limit/RetainedIncrement/Norm.lean
import_path: LandauDamping.Limit.RetainedIncrement.Norm
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
source: p15-epsilon-limit-scattering
tags:
  - retained-moments
  - scattering
---

# Retained coefficient norm estimates

## Main definitions

- `retainedSobNorm` — sum of Sobolev coefficient norms through a fixed retained order.
- `retainedSepsConst` — total triangular multiplier mass, independent of scale and horizon.
- `retainedRhsConst` — fixed combinatorial constant reserved for the RHS estimate.
- `retainedFieldMass` — coefficient lattice mass before Fourier normalization.

## Main theorems

- `retainedSobNorm_nonneg` — the retained norm is nonnegative.
- `retainedSepsConst_pos` — the multiplier constant is positive.
- `retainedRhsConst_pos` — the RHS constant is positive.
- `retainedFieldMass_nonneg` — coefficient field mass is nonnegative.
- `retainedSobNorm_sepsMoment_le` — retained finiteness and measurability are preserved with a uniform norm bound.
- `retained_dtMoment_le` — streaming spends one frequency weight and uses only retained moments.
- `gradVCoeff_apply_eq_dtMoment_zero`, `retained_gradVCoeff_le` — the background gradient is the time-zero streaming coefficient and obeys the same retained bound.
- `sobolevNormQ_le_retainedSobNorm` — a single retained coefficient's Sobolev norm is at most the retained sum.
- `q0Admissible.nonneg` — the admissible low Sobolev order is nonnegative, being above the dimension.
- `fourierModeNormalization_pos` — the Fourier mode normalization is positive (the tree carried only the nonnegative form).
- `sobolevNormQ_shearDot_vector_zero_le` — componentwise sheared `L¹ * L² → L²` with exact lattice-field mass and finiteness descent.
- `retained_h1_le_energy` — full retained energy controls the H1 norm at any lower retained order.

## Implementation status

Proof bodies are saved without placeholders; elaboration is pending under the user's instruction
to defer Lean checks. The full RHS estimate remains unimplemented here.

## Deferred tasks

`MATH-R10-top-moment-FTC-budget` and `MATH-P15-duhamel-F5` own the remainder of the retained
increment route in `_formalization/r10_retained_evolution_followup.blueprint.md`.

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

`gradVCoeff_eq_dtMoment_zero` was **renamed** to `gradVCoeff_apply_eq_dtMoment_zero`: the
identically-named declaration in `Limit/EpsilonLimit/HkmClass/RhsLineDeriv.lean` is the
function-level statement and this one is its `j`-component, and once both files are imported from
`LandauDamping/All.lean` a duplicate is a hard environment error rather than an index complaint.
