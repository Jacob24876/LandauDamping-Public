---
module_path: LandauDamping/Physical/IndependentEquilibriumInput.lean
import_path: LandauDamping.Physical.IndependentEquilibriumInput
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - equilibrium
  - independent statement
  - Fourier synthesis
---

# Independent equilibrium input

## Main definitions

None.

## Main theorems

- `FiniteAnalyticCoeff.memLp`, `FiniteAnalyticCoeff.weightedSq_integrable`, `FiniteAnalyticCoeff.integrable` — positive-radius finite analytic coefficients lie in unweighted `L²` and `L¹`, and their displayed weighted square is integrable.
- `analyticMomentFamily_velocityDilate_ae_eq_of_isVelSynthesis` — identifies each independently synthesized velocity moment almost everywhere with the canonical coefficient, including the degree sign.
- `analyticProfileL2_velocityDilate_of_isVelMomentSynthesisOn` — transfers finite analytic coefficient control to the canonical chart-side analytic `L²` condition.
- `physicalMomentSum_velocityDilate_eq_analyticVelNorm_sum` — identifies the canonical finite physical moment sum exactly with the independent displayed sum.
- `analyticMomentFamily_velocityDilate_zero_conjRefl` — derives the canonical zero-moment reflected-conjugate symmetry from pointwise reality of the equilibrium.

## Mathematical role

These lemmas complete the proof-layer conversion from the independent theorem's finite equilibrium
coefficient family to the canonical dilated Schwartz equilibrium used by the source construction.

## Downstream users

The final public theorem uses the completed equilibrium conversion.

## Deferred tasks

None.

## Main theorems

- `inverseAnalyticWeight_memLp` — The inverse positive analytic weight belongs to L2 (private helper).
- `velocityAnalysis_neg_eq_conj_of_real` — Reflection conjugates velocity analysis of a real profile (private helper).
