---
module_path: LandauDamping/Limit/ScatteringCurrent.lean
import_path: LandauDamping.Limit.ScatteringCurrent
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-continuity
    declaration: ScatteringData.continuity_equation_signedCurrent
    status: partial
    divergence: The derivative identity is restricted to positive time and uses a coefficient
      current whose equality to the physical current requires a separate synthesis bridge.
tags:
  - scattering
  - signed-moments
---

# Signed moment conversion

## Main definitions

- `unsignedMomentCoeff` — conversion by the degree sign.
- `signedCurrentCoeff` — the current coefficient obtained by negating the stored first moment.

## Main theorems

- `norm_unsignedMomentCoeff` — conversion preserves norms.
- `ScatteringData.continuity_equation_signedCurrent` — the coefficient continuity identity.
- `pointwise_scattering_budget_impossible` — the old top-order pointwise proof overspends its budget.

## Deferred tasks

Physical synthesis and right-endpoint differentiation remain in
`MATH-R10-continuity-sign-convention`; this conversion alone does not build a physical solution.
