---
module_path: LandauDamping/Limit/RegularizerError/Combined.lean
import_path: LandauDamping.Limit.RegularizerError.Combined
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - regularizer
  - epsilon-limit
  - cauchy
alignment:
  - label: lem:P15-reg-error
    declaration: Jeps_sub_id_xlowLo_le
    status: partial
    divergence: The Lean result is restricted to moments of order at most `floor(m)-1`, makes the standing integer-order and Gevrey-finiteness hypotheses explicit, and uses the valid general-`q0` modulus `epsilon + epsilon^(nuOf P q0)` because admissibility gives only positive `nuOf`, not `nuOf >= 1`.
  - label: eq:P15-Seps-error
    declaration: Jeps_sub_xlowLo_le
    status: partial
    divergence: The Lean result is restricted to moments of order at most `floor(m)-1`, makes the standing integer-order and Gevrey-finiteness hypotheses explicit, and uses the valid positive-power modulus at `max epsilon epsilon'`; this preserves the source's qualitative `o(1)` conclusion but does not claim its displayed linear rate.
---

# Combined velocity regularizer error

## Main definitions
- `xlowNormLo` — the low-index `X_low` norm with one velocity moment reserved.
- `jRate` — the dimension/order aggregation constant.
- `jModulus` — the valid general-order modulus `epsilon + epsilon ^ nuOf P q0`.

## Main theorems
- `jRate_pos`, `jModulus_pos`, `jModulus_mono` — positivity and monotonicity of the constants.
- `Jeps_sub_id_xlowLo_le` — convergence of `Jeps epsilon` to the identity in `X_low` on the one-moment-lower range.
- `Jeps_sub_xlowLo_le` — the two-parameter regularizer difference bound through the identity.

## Mathematical role
Combines the heat-convolution and spatial cutoff estimates into the `J_epsilon` half of `lem:P15-reg-error`.

## Downstream users
The regularized difference remainder and Cauchy stability theorem.

## Compatibility notes
The positive-power modulus tends to zero for every admissible `q0`; using a linear modulus would require the false unstated assertion `1 <= nuOf P q0`.

## Deferred tasks
None.

## Main helper declarations

- `xlowNormLo_le_xlowNorm`, `xlowNormLo_add_le`, `xlowNormLo_sub_le`, `continuous_momentFamily`, `aestronglyMeasurable_mixedCoeffUncurry_momentFamily`, `aestronglyMeasurable_heatDiff`, `aestronglyMeasurable_Pieps_mul`, `aestronglyMeasurable_mixedCoeffUncurry_Jeps`, `weightedCoeffSq_Jeps_ne_top`, `weightedCoeffSq_sobolev_ne_top_of_gevrey`, `mixedCoeffL2_of_gevrey_ne_top`, `sobolevNormQ_Pieps_mul_le`, `weightedCoeffSq_Pieps_mul_ne_top`, `sum_low_shifted_gevreyNormB_le`, `sum_low_shifted_sobolevNormQ_le` — low-range norm algebra, measurability, finiteness, and regularizer contraction helpers.
