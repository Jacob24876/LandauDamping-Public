---
module_path: LandauDamping/Limit/RegCauchy/Rem.lean
import_path: LandauDamping.Limit.RegCauchy.Rem
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - remainder
  - regularizer
---

# Regularized remainder helper layer

## Main definitions and theorems

2026-09-07 correction: field-trace embedding now uses order `d / 2 + 1` and heat-difference order `d / 2 + 2`, rather than the full retained order and one more. `regFieldDiffAmp` and its downstream algebra use the same reduced orders. Source implementation; Lean verification pending.

- `RegClass.hL2Top_descend`, `RegClass.hfinTop_descend`, `regFieldDiff_modeBounds`, `regFieldDiffAmp`, `regFieldDiff_modeBounds_M`, `reg_fieldModeBounds_at`, `xlowNormLo_extraMomentParameters`, `Jeps_sub_xlow_le_of_extra_moment`, `fieldCoeff_sub_eps_eq_bareFieldCoeff_Jeps_sub`, `sepsDtReserveOrder`, `sepsDtReserveConst`, `sepsDtReserveConst_nonneg`, `sobolevWeight_mul_norm_dtSymbol_mul_abs_sepsSymbol_sub_le_gevrey`, `sobolevNormQ_dtMul_Seps_sub_le_gevrey`, `xlowNorm_dtMul_Seps_sub_le_gevrey`, `xlowNorm_dtMul_Seps_sub_le_gevrey_Icc`, `sum_xlowNorm_dtMul_Seps_sub_le_gevrey_Icc`, `xlowNorm_shearDot_dtMoment_sepsMoment_le`, `regRemModulus`, `regRemModulus_pos` — extra-moment descent, field bounds, streaming reserve, and the authoritative remainder modulus.

## Mathematical role

Collects the reusable estimates feeding the exact four-family assembly.

## Deferred tasks

None.
