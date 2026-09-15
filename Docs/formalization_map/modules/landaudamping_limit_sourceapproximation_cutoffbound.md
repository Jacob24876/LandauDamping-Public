---
module_path: LandauDamping/Limit/SourceApproximation/CutoffBound.lean
import_path: LandauDamping.Limit.SourceApproximation.CutoffBound
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanLD-datum-construction
tags:
  - landau-damping
  - source-approximation
  - cutoff
  - gevrey
  - coefficient-carrier
---

# `LandauDamping/Limit/SourceApproximation/CutoffBound.lean`

## Main definitions

- `sourceCutoffConst` — the epsilon-independent Young constant at the largest datum radius.
- `sourceHeatKernel` — the heat kernel carrying the `P.lam1` Gevrey factor.

## Main theorems

- `one_le_sourceCutoffConst`, `sourceCutoffConst_pos`, `sourceCutoffConst_nonneg` — sign facts for the named constant.
- `sourceHeatKernel_nonneg`, `continuous_sourceHeatKernel`, `integrable_sourceHeatKernel`, `integral_sourceHeatKernel_le` — positivity, regularity, integrability, and uniform mass control of the kernel.
- `source_weight_mul_thetaeps_le` — transports every order-zero source weight at `0 ≤ μ ≤ P.lam1` through the heat convolution.
- `lintegral_source_Jeps_le` — the fibrewise extended-valued Young estimate.
- `weightedCoeffSq_source_Jeps_le` — the estimate summed over lattice modes.
- `sqrt_weightedCoeffSq_source_Jeps_le` — the retained real weighted norm bound under finite source energy.

## Mathematical role

Packet D needs a cutoff estimate whose constant is chosen before the approximation scale and the
datum.  The repaired regularizer's mode cutoff costs at most one, while its heat convolution costs
the `L¹` mass of `Theta_epsilon(w) exp(P.lam1 * jbr(w)^P.s)`.  Gaussian absorption bounds this mass
uniformly for `0 < epsilon ≤ 1`; monotonicity then covers every source radius below `P.lam1`,
including `datumRadius P`.

## Deferred tasks

None.
