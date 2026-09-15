---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentWeakNaming.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentWeakNaming
namespace: LandauDamping.Limit
dependency_layer: Stability
status: deferred
tags:
  - epsilon-limit
  - moments
  - weak-naming
  - test-separation
---

# Retained weak moment naming

This module derives the retained velocity-moment naming identities in the tested topology and
proves that finite-mode Schwartz tests separate square-integrable fields on the mixed coefficient
carrier.  It then identifies every retained canonical moment of two limits whose zeroth members
agree almost everywhere.

## Main declarations

- `CoeffSchwartzTest.coordDeriv` — differentiation of each test fibre in one velocity-frequency
  coordinate, retaining the same finite lattice support.
- `mixedCoeff_ae_eq_of_forall_coeffTestPairing_eq` — equality of every finite-mode Schwartz
  pairing identifies two mixed coefficient fields almost everywhere.
- `integral_star_mul_fderiv_coord_eq_neg` — the exact one-coordinate integration-by-parts identity
  in the pairing's conjugate-first-slot convention.
- `EpsilonLimitSetup.regMoment_test_naming_step` — the tested naming identity for a regularized
  retained hierarchy.
- `EpsilonLimitSetup.limitMoment_test_naming` — passage of that identity through the canonical
  `L²` limit using `regMoment_test_tendsto`.
- `EpsilonLimitSetup.limitMoment_eq_ae_of_zero_eq_ae` — equality almost everywhere of every
  retained canonical moment from equality almost everywhere of the zeroth moment.

The construction uses no top-order pointwise representative and no extra Sobolev-embedding
budget.  Elaborator validation is deferred with the rest of the combined R10 packet at the user's
request.

No `alignment:` row or source label is attached: the declaration is an exact helper.
