---
module_path: LandauDamping/Limit/EquilibriumBridge/ConstructionConstant.lean
import_path: LandauDamping.Limit.EquilibriumBridge.ConstructionConstant
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - landau-damping
  - equilibrium
  - quantitative
  - r12
---

# Construction constant at a Schwartz equilibrium

## Main definitions

- `analyticCstarUpper`, `analyticTopEnerConstUpper`, `analyticRegUniformConstUpper` — coefficient-family-free upper constants obtained from a physical analytic moment bound.

## Main theorems

- `Cstar_mono_Theta0`, `KEnerAt_le_of_Cstar_le` — scalar monotonicity used to pass the equilibrium norm cap through the background and energy constants.
- `analyticCstarUpper_nonneg`, `analyticTopEnerConstUpper_nonneg`, `analyticRegUniformConstUpper_nonneg` — nonnegativity licenses for the three named caps.
- `topEnerConst_analyticMomentFamilyOfSchwartz_le`, `regUniformConst_analyticMomentFamilyOfSchwartz_le` — quantitative bounds for the construction constants of the analytic Schwartz family.
- `EquilibriumClass.regUniformConst_schwartz_le` — the public form specialized to the analytic constants stored by the equilibrium class.

## Mathematical role

The quantitative norm bridge bounds `bgThetaZero`, `xmidNorm`, and `xlowNorm` by named absorption
costs times the displayed physical moment sum. Monotonicity of the explicit scalar formulas then
propagates the first bound through `Cstar` and `KEnerAt`. Taking the same maxima as
`regUniformConst` gives an upper bound depending only on the parameters, the two equilibrium
analytic constants, the regularization ceiling, the source analytic radius, and the physical
moment bound.

## Source correspondence

- No new `alignment:` row is claimed. These declarations expose quantitative dependency control for the already-recorded construction constant.

## Deferred tasks

- None.
