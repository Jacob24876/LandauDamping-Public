---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/ClassOn.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOn
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - hypothesis-class
  - horizon
---

# Horizon-indexed uniqueness class data

## Main definitions

- `UnregClassOn` — existing single-solution size/regularity fields restricted to the horizon, plus coefficient time continuity.
- `UnregClass.restrictOn` — every existing global class member enters the horizon class; endpoint continuity follows from its equation.
- `UnregProfileSolutionOn.reduceMoments` — restrict the solution's retained range without changing its coefficients or equation.
- `UnregClassOn.reduceMoments` — preserve class membership at every smaller admissible moment order.
- `HasPolynomialEnvelopeOn` — finite-order polynomial envelope with one uniform constant.

## Main theorems

- `s3RegX_mono_order` — monotonicity of the S3 differentiation range.
- `UnregClass.hasPolynomialEnvelopeOn` — every advertised global competitor supplies the needed polynomial envelope on `n+q<=floor P.m`.

## Mathematical role

The horizon presentation does not exclude original global class members. The direct envelope
interface can be derived for those members as well as for the constructed limit, preserving
the competitor class. The equation stays in `UnregProfileSolutionOn`.

## Compatibility notes

Source implementation, pending Lean validation. This defines the carrier and preservation map;
it does not yet port the comparison consumers or construct every field at the epsilon limit.
Those remain in `MATH-R9-limit-class-membership` and `MATH-P15a-uniqueness-assembly`.
