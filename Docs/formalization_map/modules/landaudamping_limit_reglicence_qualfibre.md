---
module_path: LandauDamping/Limit/RegLicence/QualFibre.lean
import_path: LandauDamping.Limit.RegLicence.QualFibre
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
tags:
  - regularized-solution
  - hypothesis-class
  - integrability
---

# The qualitative `RegClass` fibre data, from the Gevrey finiteness alone

## Main definitions

None.

## Main theorems

- `weightedCoeffSq_pmid_ne_top_of_gevrey` — under `Limit.pmidAdmissible`, the bare Sobolev
  finiteness at the intermediate order `p_mid = q₀ + d + 1` follows from the Gevrey finiteness at
  `σ + 1` by the pointwise domination `Limit.sobolevWeight_le_sobolevGevreyWeight`.
- `fibreL2_pmid_of_gevrey_fin` — **`RegClassResidual.hL2` and `hL2Top` cost nothing beyond the
  top-range Gevrey finiteness**: `Limit.integrable_flatFibre_sq_of_gevrey_ne_top` at `ρ = p_mid`,
  with fibre measurability sliced from `RegProfileSolution.hmeas`. The moment degree is a
  parameter, so one theorem serves both fields.
- `l1L2Norm_ne_top_of_gevrey_fin` — **`RegClassResidual.hl1L2` likewise**: the weight domination
  above, then the discrete Cauchy–Schwarz of
  `Limit.l1L2Norm_ne_top_of_weightedCoeffSq_ne_top`, whose threshold `d/2 < p_mid` is implied by
  `d < q₀` with room to spare.
- `integrable_thetaepsHeat_mul_moment_of_gevrey_fin` — every heat convolution against a
  Gevrey-finite profile moment exists, at **every** moment index the finiteness reaches:
  `Limit.mixedCoeffL2_of_gevrey_ne_top` followed by
  `FieldTrace.integrable_thetaepsHeat_mul_fiber`.

## Mathematical role

`Limit.RegClassResidual` lists four qualitative moment fields that carry no class constant —
`hL2`, `hL2Top`, `hl1L2`, `hint`. This module shows all four are consequences of a single datum the
regularized construction already produces: clause 4 of
`Limit.exists_regProfileSolution_uniformNumerical_of_classes`, the Gevrey finiteness
`weightedCoeffSq Ψ_{σ+1,λ(t),s} (a_α(t)) ≠ ⊤` on `|α| ≤ ⌊m⌋ + 1`. Nothing here is new analysis;
each theorem is a two-step composition of landed facts, and the point is that the composition
exists, so that three of the four stop being hypotheses of
`Limit.exists_regClassFamily_uniform_of_classes`.

The moment range is exactly the one the Gevrey finiteness covers. Outside `|α| ≤ ⌊m⌋ + 1` the
construction asserts nothing about `a_α`, and none of these conclusions is available there.

## Downstream users

`Limit/EpsilonLimit/InstanceUniform.lean` — `Limit.regClassResidual_of_qual` now fills
`RegClassResidual.hL2`, `hL2Top` and `hl1L2` from its own `hfinTop` argument, and
`Limit.RegClassQual` is correspondingly down from six fields to three.

## Compatibility notes

`integrable_thetaepsHeat_mul_moment_of_gevrey_fin` is stated but **not** consumed by
`regClassResidual_of_qual`, because `RegClassResidual.hint`'s binder runs over *all* multi-indices
while this theorem covers only those the Gevrey finiteness reaches. The gap is a binder, not
mathematics: `Limit.RegClass.hint_zero_at` already derives the `α = 0` case from `RegClass.hfinTop`
and `RegClass.hmeasfib`, and a census finds `RegClass.hint` spent at `α = 0` and nowhere else
(eight sites in `Limit/RegCauchy/Lin.lean`, `Rem.lean`, `RemAssembly.lean`). Deleting the field
from `Limit.RegClass` is the fix; see `MATH-P15D-regclass-globaldata`.

## Deferred tasks

- `MATH-P15D-regclass-globaldata` — `hint`'s all-`α` binder, and the equilibrium fields `hf0` and
  `hf0meas`, are what remains of `Limit.RegClassQual`.
