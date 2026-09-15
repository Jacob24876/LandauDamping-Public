---
module_path: LandauDamping/Limit/EpsilonLimit/DissBounds.lean
import_path: LandauDamping.Limit.EpsilonLimit.DissBounds
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - bounds
  - dissipation
alignment:
  - label: eq:P15-limit-bounds
    declaration: EpsilonLimitSetup.limit_Diss_eps_le
    status: proved
    divergence: "Fixed-horizon dissipation inheritance is proved for the finite retained moment hierarchy, with the regularized construction's measurability and finiteness licences explicit."
---

# Dissipation inherited by the epsilon limit

## Main definitions

- `xlowCoordWeightedSq`, `dissSqMass`, `rawDissMass` — the carrier weighted square and the honest extended-real pointwise and time-integrated dissipation masses.

## Main theorems

- `eLpNorm_mul_lowerSemicontinuous`, `eLpNorm_mul_le_liminf_of_tendsto_Lp`, `eLpNorm_mul_sq_le_liminf_of_tendsto_Lp` — lower semicontinuity for an unbounded measurable multiplier on `Lp`.
- `xlowCoordWeightedSq_le_liminf`, `xlowCoordWeightedSq_xlowCoeffRep`, `xlowCoordWeightedSq_regXlowPoint` — transfer lower semicontinuity between the carrier and raw coefficient representatives.
- `tsum_le_liminf_of_le_liminf`, `finset_sum_le_liminf_of_le_liminf` — countable and finite Fatou forms for lower-semicontinuous summands.
- `EpsilonLimitSetup.limit_dissSqMass_le_liminf`, `EpsilonLimitSetup.limit_rawDissIntegrand_le_liminf`, `EpsilonLimitSetup.limit_rawDissMass_le_liminf` — pointwise, weighted, and time-integrated lower-semicontinuity.
- `dissMass_le_rawDissMass`, `rawDissMass_eq_dissMass_of_ae_finite`, `EpsilonLimitSetup.limit_Diss_eps_le` — eliminate totalized-real junk and conclude the inherited dissipation bound.

## Mathematical role

Closes item 30's final bound by applying Fatou first to the finite retained moment sum and then in
time, entirely in extended nonnegative reals until the last square-root conversion.

## Downstream users

The assembled fixed-horizon finite-moment Gevrey limit.

## Deferred tasks

None.

