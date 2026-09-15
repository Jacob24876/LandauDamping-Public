---
module_path: LandauDamping/Book/PublicAssembly/IndependentTheorem.lean
import_path: LandauDamping.Book.PublicAssembly.IndependentTheorem
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: thm_MV_public_implies_independent
    status: partial
    divergence: Full independent conclusion under the approved open Gevrey range, real Schwartz equilibrium and Hermitian potential, strengthened class orders K at least 5d+6 and L at least 2d+4, and moment budget L+floor(d/2)+2 at most m at most M0; coefficients use literal finite synthesis with measurable finite norms and a numerical equilibrium cap. These explicit restrictions remain relative to the source class orders.
tags:
  - public-assembly
  - scattering
---

# IndependentTheorem

## Main theorems

- `thm_MV_public_implies_independent` — The full independent public theorem, with constants chosen before the class orders, potential, equilibrium, and perturbation.

## Mathematical role

Discharges all internal construction, equilibrium, and uniqueness licences from the independent public assumptions. The zero and positive exact-size cases have the same uniform constants.
