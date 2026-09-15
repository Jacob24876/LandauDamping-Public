---
module_path: LandauDamping/Limit/RegularizerError/HeatDiff.lean
import_path: LandauDamping.Limit.RegularizerError.HeatDiff
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - regularizer
  - epsilon-limit
  - approximate-identity
alignment:
  - label: lem:P15-reg-error
    declaration: sobolevNormQ_conv_sub_self_le
    status: proved
---

# Heat-convolution regularizer error

## Main definitions
None.

## Main helper declarations

- `integrable_thetaepsHeat_jbr_mul_norm`, `integral_thetaepsHeat_jbr_mul_norm_le`, `eLpNorm_sobolevWeight_comp_sub_eq`, `sobolevWeight_le_segment`, `norm_clm_apply_le_sum_coord_mul_norm`, `euclidCoordDerivX_momentFamily`, `ennFiberL2_sobolevWeight_norm_eq_eLpNorm`, `ennFiberL2_sobolevWeight_norm_eq_eLpNorm_real` — heat-kernel moments and fibrewise derivative-to-norm bridges.

## Main theorems
- `eLpNorm_sobolevWeight_translate_sub_self_le` — weighted `L2` translation continuity from the moment-family derivative identity.
- `eLpNorm_sobolevWeight_heatDiff_fibre_le` — the heat-kernel error on one lattice fibre.
- `ennMixedL2_conv_sub_self_le` — the mixed weighted `ENNReal` square majorant.
- `weightedCoeffSq_conv_sub_self_ne_top` — finiteness of the heat-error weighted square.
- `sobolevNormQ_conv_sub_self_le` — the heat-convolution half of `lem:P15-reg-error`, costing one velocity moment and one power of epsilon.

## Mathematical role
Quantifies convergence of the velocity-frequency heat convolution to the identity in the mixed Sobolev norm.

## Downstream users
The combined `Jeps - I` estimate and regularized Cauchy stability.

## Compatibility notes
The proof uses AnalysisBase's generic integral Minkowski theorem and its normalized Gaussian first-moment constant, while the mixed Peetre weight and velocity-moment derivative identity remain in the Landau layer.

## Deferred tasks
None.
