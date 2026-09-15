---
module_path: LandauDamping/Limit/RegCauchy/RemAssembly.lean
import_path: LandauDamping.Limit.RegCauchy.RemAssembly
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - remainder
  - pairing
alignment:
  - label: prop:P15-cauchy
    declaration: xlowNorm_diffRemMoment_le
    status: partial
    divergence: "The full four-term remainder is proved with the approved one-extra-moment RegClass fields and the honest jModulus + varpi + max-squared rate, rather than the blueprint's obsolete linear-max display. Constants are explicit but deliberately non-sharp."
---

# Four-term remainder assembly and pairing bridge

## Main definitions and theorems

- `XlowEstimate`, `RegRemainderInput`, `raiseSigmaFor`, `q0Admissible_raiseSigmaFor_add_one`, `XlowEstimate.neg`, `XlowEstimate.add`, `XlowEstimate.sub`, `diffRemOne`, `diffRemTwo`, `diffRemThree`, `diffRemFour`, `diffRemMoment_eq_four`, `regFieldDiffAmp_nonneg`, `diffRemOneBound`, `diffRemOne_estimate`, `diffRemTwoBound`, `diffRemTwo_estimate`, `diffRemThreeBound`, `diffRemThree_estimate`, `diffRemFourBound`, `diffRemFour_estimate`, `diffRemRawBound`, `remFieldEnvelope`, `remFieldEnvelope_nonneg`, `remFieldPhi_le`, `remFieldEnvelope_mul_right`, `regFieldDiffUnitAmp`, `regFieldDiffAmp_le_unit_mul_max`, `regRemConst`, `regRemConst_nonneg`, `diffRemRawBound_le`, `diffRemMoment_estimate_raw`, `diffRemMoment_meas_fin`, `xlowNorm_diffRemMoment_le`, `rem_memLp_sobolevMulCoeff`, `regRemainderInput_of_class` — exact family decomposition, retained licences, quantitative bound, and the combined linear-plus-remainder pairing seam.

## Mathematical role

Closes blueprint item 22. Each of the four landed remainder families is estimated separately, then assembled at the authoritative modulus. The pairing theorem splits the total coefficient pairing only after converting the linear and remainder terms to `L²`.

## Downstream users

`reg_cauchy_stability`, `reg_cauchy_tendsto`, and Layer E's limit construction.

## Deferred tasks

None.
