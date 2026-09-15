---
module_path: LandauDamping/Limit/RegCauchy/Tendsto.lean
import_path: LandauDamping.Limit.RegCauchy.Tendsto
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - tendsto
  - regularized-solution
alignment:
  - label: prop:P15-cauchy
    declaration: reg_cauchy_tendsto
    status: partial
    divergence: "The fixed-time positive-scale Cauchy conclusion is proved with the honest
      jModulus + varpi + max-squared remainder rate. It is conditional only on the scale-wise
      RegEnergyInput family; item 22 derives the combined remainder bridge from RegClass."
---

# Vanishing of the regularized Cauchy bound

## Main definitions

- `positiveScalePairs` — pairs of strictly positive regularization scales.

## Main theorems

- `regRemModulus_tendsto` — the complete corrected remainder modulus tends to zero as both scales
  tend to zero through positive values.
- `regCauchyBound_tendsto` — the scalar Grönwall right-hand side tends to zero when its initial
  energy and forcing amplitude do.
- `reg_cauchy_tendsto` — the fixed-time solution difference tends to zero in `xlowNorm` for a
  licensed positive-scale regularized family.

## Mathematical role

Reads item 24 as a genuine `o(1)` statement.  The proof retains the low-moment `jModulus`,
top-moment `varpi`, and quadratic cross-scale streaming reserve, establishes eventual
`max eps eps' <= 1`, and squeezes the nonnegative solution norm by the vanishing Grönwall bound.

## Downstream users

Blueprint item 28, the construction of the unregularized limit from the Cauchy family.

## Compatibility notes

The conclusion is pointwise at each fixed `t ∈ [0,T]`; it does not silently claim uniform-in-time
convergence beyond the quantitative item-24 estimate available in this layer.

## Deferred tasks

- `MATH-P15D-energy-input` — discharge the scale-wise `RegEnergyInput` family.
