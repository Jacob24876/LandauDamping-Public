---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalContinuity.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalContinuity
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-continuity
    declaration: GlobalEquationFamily.hasDerivAt_globalTrace
    status: partial
    divergence: >-
      Asserted at every positive time only: no horizon of the family has the origin in its
      interior, so the forward one-sided derivative at time zero is a separate obligation and
      is not claimed.
  - label: eq:P15-continuity
    declaration: GlobalEquationFamily.deriv_globalTrace
    status: partial
    divergence: >-
      The identity is stated at every positive time only, and with the sign plus-i rather than
      the source's minus-i, the stored moments satisfying the plus-i velocity-frequency naming
      identity (see `MATH-R10-continuity-sign-convention`).
tags:
  - epsilon-limit
  - r10
  - global-horizon
  - continuity-equation
---

# `LandauDamping/Limit/EpsilonLimit/GlobalContinuity.lean`

## Main definitions

- `GlobalEquationFamily.globalDtTrace` -- the named time derivative of the density trace at the global carrier.

## Main theorems

- `GlobalEquationFamily.hasDerivAt_globalTrace` -- the density trace is differentiable in time at every positive time, with derivative `globalDtTrace`.
- `GlobalEquationFamily.deriv_globalTrace` -- the same in `deriv` form, the shape `ScatteringData.continuity_equation` re-exports.

## Mathematical role

`Limit.EpsilonLimitEquationSetup.hasDerivAt_bareTrace_limitMomentRep` is the source continuity
lemma at a fixed horizon, on that horizon's *interior*. Every positive time is interior to the
horizon `ceil t + 1`, and the global zeroth coefficient is that horizon's own representative on a
whole neighbourhood, so the derivative transfers with no horizon binder.

This is obstruction (iv) of `MATH-R6-scatteringdata-unconstructed` -- a `HasDerivAt` of the
density trace in time at the moving evaluation point -- supplied at the global carrier.

## Compatibility notes

`Limit.ScatteringData.hdtTrace` separates the positive-time derivative from a forward derivative
at the origin. This module supplies the former; `GlobalTraceEndpoint.lean` supplies the latter.

## Deferred tasks

The forward endpoint is discharged by
`GlobalEquationFamily.hasDerivWithinAt_globalTrace_zero` in `GlobalTraceEndpoint.lean`.
