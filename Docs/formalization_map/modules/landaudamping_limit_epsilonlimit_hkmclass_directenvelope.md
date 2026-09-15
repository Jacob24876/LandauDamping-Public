---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/DirectEnvelope.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.DirectEnvelope
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - epsilon-limit
  - uniqueness
  - gevrey
---

# Direct polynomial envelopes of retained limiting moments

## Main definitions

- `limitPolynomialEnvelopeConst` — positive horizon-uniform envelope constant, valid also for zero amplitude.

## Main theorems

- `limitPolynomialEnvelopeConst_pos` — positivity from the parameter and trace conditions.
- `EpsilonLimitSetup.polynomialEnvelope_limitMomentRep` — polynomial envelopes at any nonnegative order using only the original retained-moment budget `|beta|+q<=floor P.m`.
- `momentTraceOrder_double_add_two_le` — all-dimensional arithmetic: the public floor budget covers twice the minimal trace order plus two.
- `EpsilonLimitSetup.regularity_and_envelope_at_traceOrder` — zeroth-fibre regularity and direct envelopes simultaneously at the minimal uniqueness moment order.

## Mathematical role

The retained representative already has a Gevrey bound; the exponential beats the required
polynomial directly. There is no second Sobolev trace and no additional moment cost. This is
membership data only, not a Gevrey-dependent uniqueness argument.

## Compatibility notes

Source implementation is pending Lean validation under the user-requested build pause. This
helper supports the remaining class/consumer correction in `MATH-R9-limit-class-membership`;
it does not itself establish horizon class membership or uniqueness.
