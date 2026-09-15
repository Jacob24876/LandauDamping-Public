---
module_path: LandauDamping/Limit/SourceApproximation/SynthesisConvergence.lean
import_path: LandauDamping.Limit.SourceApproximation.SynthesisConvergence
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - source-approximation
  - weighted-l2
  - coefficient-l1
  - reconstruction
---

# Weighted coefficient convergence and synthesis

## Main definitions

- `sobolevL2ToL1Const` — a finite positive constant for the joint mixed-frequency weighted Cauchy--Schwarz estimate.

## Main theorems

- `sobolevL2ToL1Const_pos`, `sobolevL2ToL1Const_nonneg` — sign facts for the named constant.
- `inverseSobolevWeight_memLp`, `inverseSobolevWeightC_memLp` — private real- and complex-valued square-integrability witnesses for the inverse Sobolev weight.
- `integrable_of_sobolevMulCoeff_memLp` — weighted coefficient `L²` membership implies joint coefficient `L¹` integrability when the order exceeds the mixed dimension threshold.
- `integral_norm_le_sobolevL2ToL1Const_mul` — quantitative joint coefficient `L¹` control by the Sobolev-multiplied `L²` seminorm.
- `tendsto_integral_norm_sub_of_tendsto_sobolevMulCoeff_Lp` — weighted seminorm convergence implies convergence of the joint coefficient `L¹` distance.
- `tendsto_integral_norm_sub_of_tendsto_CoeffL2` — the same implication from convergence of stored `CoeffL2` representatives and their almost-everywhere identifications.
- `norm_profileReconstruction_le_coeffL1` — the physical reconstruction is uniformly bounded by joint coefficient mass with both Fourier normalization constants explicit.
- `profileReconstruction_sub_tendsto_zero_of_L1` — joint coefficient `L¹` convergence gives pointwise convergence of reconstructed differences.
- `EpsilonLimitSetup.regMoment_L1_tendsto` — every retained regularized moment converges in joint coefficient `L¹` along the fixed positive scale sequence.
- `EpsilonLimitSetup.regMoment_profileReconstruction_sub_tendsto_zero` — the reconstructed retained-moment difference converges pointwise to zero.

## Mathematical role

The inverse polynomial weight is square integrable exactly under `q0 > d`. Cauchy--Schwarz then
turns the existing weighted carrier convergence into absolute mixed-frequency convergence. The
source reconstruction/Fubini bridge converts that estimate into physical pointwise convergence,
without charging an additional retained velocity-moment derivative.

## Downstream users

Finite-scale moment reconstruction and the global retained-moment identification.

## Deferred tasks

None.
