---
module_path: LandauDamping/Physical/SourceReconstructionReal.lean
import_path: LandauDamping.Physical.SourceReconstructionReal
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - physical solution
  - conjugate symmetry
  - reality
---

# Reality of the constructed physical solution

## Main theorem

- `EpsilonLimitEquationSetup.star_classicalSolution_eq_self` — the finite-horizon reconstructed solution is real-valued.
- `GlobalEquationFamily.star_globalClassicalSolution_eq_self` — the global reconstructed solution is real-valued at every time.

## Mathematical role

The propagated conjugate symmetry of the zeroth limiting coefficient and the matching equilibrium
symmetry are converted into pointwise reality by the mixed Fourier reconstruction theorem.  The
global statement uses the common horizon family, including its existing negative-time zero
extension for the perturbation.

## Deferred tasks

None.
