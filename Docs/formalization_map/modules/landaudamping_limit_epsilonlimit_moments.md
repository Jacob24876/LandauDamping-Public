---
module_path: LandauDamping/Limit/EpsilonLimit/Moments.lean
import_path: LandauDamping.Limit.EpsilonLimit.Moments
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - moments
  - lp
alignment:
  - label: thm:P15-limit
    declaration: xlowCoeffRep_xlowLpOf_ae
    status: partial
    divergence: "The retained completed-carrier coordinates are reconstructed as measurable raw coefficient representatives and agree almost everywhere with embedded regularized coefficients. Closure of the finite velocity-moment identities is the next step."
---

# Representatives of retained limit moments

## Main definitions

- `xlowCoeffRep` — divides the standard `Lp.coeFn` representative by the positive Sobolev weight.

## Main theorems

- `xlowCoeffRep_aestronglyMeasurable`, `sobolevMulCoeff_xlowCoeffRep`, `xlowCoeffRep_weightedCoeffSq_ne_top`, `xlowCoeffRep_xlowLpOf_ae` — prove measurability, exact reweighting, finite Sobolev mass, and almost-everywhere recovery after embedding.
- `tendsto_xlowLp_apply` — extracts strong convergence of every retained coordinate.

## Mathematical role

Turns each retained coordinate of the complete carrier back into a raw coefficient field without
claiming any uncontrolled moment. Pointwise zeroth-moment selection is handled separately by the
finite-moment trace argument.

## Downstream users

The retained moment identities, inherited bounds, and limiting field.

## Compatibility notes

The representative is canonical only modulo the coefficient measure, as expected for `Lp`.

## Deferred tasks

- `MATH-P15-duhamel-F5` — the separate time-continuity upgrade remains open.
