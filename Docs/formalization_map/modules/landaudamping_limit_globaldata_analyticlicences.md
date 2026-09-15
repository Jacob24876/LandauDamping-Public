---
module_path: LandauDamping/Limit/GlobalData/AnalyticLicences.lean
import_path: LandauDamping.Limit.GlobalData.AnalyticLicences
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
tags:
  - landau-damping
  - global-data
  - measurability
  - integrability
  - reg-profile
---

# `LandauDamping/Limit/GlobalData/AnalyticLicences.lean`

Direct analytic consequences of the constructed `RegProfileSolution`.  The module avoids a
conditional provider interface: it derives time measurability from the actual evolution equation
and finite-window pointwise RHS integrability from the existing window-uniform Gevrey envelope.

## Main theorems

- `measurable_coeffPairing_of_joint` passes joint coefficient measurability through the fibre
  integral and then through the countable lattice sum for an arbitrary measurable parameter.
- `measurable_forcingGQ_of_joint` applies that result to both component pairings in `forcingGQ`.
  It uses their separate absolute values and the `PairingSplit` integrability data, without an
  inference from the one-sided signed RHS estimate.
- `measurable_forcingGQ_comp_of_joint` and `measurable_forcingGQ_forward_of_solution` derive the
  result on the forward-time subtype, so pairing convergence is never requested at negative time.
- `measurable_energyPairing_comp_of_joint` gives the matching forward signed-pairing measurability.
- `abs_re_pairing_regProfileRhs_le_forcingGQ` and
  `integrable_energyPairing_of_forcingGQ` give the signed retained pairing's absolute domination
  and finite-window integrability.
- `regMoment_joint_measurable_of_solution` proves joint time/coefficient measurability of every
  retained moment, using `RegProfileSolution.heqn` for time continuity and the stored spatial
  moment identity for continuity in the Euclidean coefficient variable.
- `measurable_regProfileRhs_of_solution` identifies the retained RHS with the pointwise limit of
  forward difference quotients, giving measurable time sections without adding a measurability
  field to the solution structure.
- `regProfileRhs_intervalIntegrable_of_solution` combines that measurability with the RHS half of
  the local `gevWindowRhs_of_solution` envelope.  Its constant is selected before time and may
  depend on the fixed horizon and regularization scale.

## Mathematical role

These declarations discharge the retained pointwise RHS licence used by the epsilon-limit setup
at the regularized solution already constructed by the global-data argument.  They add no public
moment, regularity assumption, or epsilon-limit antecedent.
