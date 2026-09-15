---
module_path: LandauDamping/Limit/Profile/FiniteUnreg.lean
import_path: LandauDamping.Limit.Profile.FiniteUnreg
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: p15-epsilon-limit-scattering
tags:
  - unregularized-solution
  - moments
alignment:
  - label: eq:unreg-profile
    declaration: FiniteMomentUnregProfileSolution
    status: partial
    divergence: "The velocity-moment naming identities and evolution equation are restricted to |alpha| <= floor(P.m), exactly the finite hierarchy controlled by the epsilon-limit estimates; this restriction does not weaken the solution's spatial Gevrey regularity."
---

# Finite-moment unregularized profile solutions

## Main definitions

- `FiniteMomentUnregProfileSolution`, `UnregProfileSolution.toFiniteMoment` — the selected finite-hierarchy solution interface and restriction from the older all-moment interface.

## Main theorems

None.

## Mathematical role

Aligns the target solution object with the finite velocity-moment range actually propagated by the
regularized construction and stability estimates.

## Downstream users

Layer-E equation passage and final solution assembly.

## Compatibility notes

The truncation concerns velocity moments only. The object is not called a distributional solution.

## Deferred tasks

- `MATH-P15-duhamel-F5` — recover the pointwise time derivative from the limiting Duhamel identity.
