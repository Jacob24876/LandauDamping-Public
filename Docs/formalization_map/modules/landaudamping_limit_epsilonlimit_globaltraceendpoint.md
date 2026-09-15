---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalTraceEndpoint.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalTraceEndpoint
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-continuity
    declaration: GlobalEquationFamily.hasDerivWithinAt_globalTrace_zero
    status: partial
    divergence: >-
      This declaration proves only the right derivative at t = 0. The source lemma is stated for
      every t >= 0; its positive-time part is the earlier hasDerivAt_globalTrace theorem, so the
      two declarations together cover the source interval, but this row alone does not.
  - label: eq:P15-continuity
    declaration: GlobalEquationFamily.hasDerivWithinAt_scatCoeff_trace_zero
    status: partial
    divergence: >-
      The endpoint identity is a right derivative on `[0,∞)`, and its value uses plus-i rather
      than the source's minus-i because the stored moments obey the plus-i velocity-frequency
      naming convention; no derivative from negative time is asserted.
tags:
  - epsilon-limit
  - r12
  - global-horizon
  - continuity-equation
  - endpoint
---

# `LandauDamping/Limit/EpsilonLimit/GlobalTraceEndpoint.lean`

## Main theorems

- `EpsilonLimitSetup.continuousOn_limitMomentRep_prod_closed` — joint closed-horizon continuity for a retained moment, using one additional moment for a uniform frequency Lipschitz bound.
- `EpsilonLimitSetup.continuousOn_limitMomentTrace_closed` — continuity of that moment along the moving trace curve.
- `GlobalEquationFamily.hasDerivWithinAt_globalTrace_zero` — the global density trace has right derivative `globalDtTrace 0 k` at the origin.
- `GlobalEquationFamily.hasDerivWithinAt_scatCoeff_trace_zero` — transport of the endpoint result through `scatCoeff_zero`.

## Mathematical role

The derivative on positive time extends to the origin because its finite first-moment sum is
right-continuous there. The helper spends `2 + q ≤ floor m`: one moment selects the first moment
and one supplies its uniform frequency derivative. The public completion threshold supplies this
budget without adding a public assumption.

## Source resolution

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, lines 1206–1208:
`lem:P15-continuity` and `eq:P15-continuity`.

## Deferred tasks

None.
