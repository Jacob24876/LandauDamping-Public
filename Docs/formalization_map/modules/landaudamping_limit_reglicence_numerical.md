---
module_path: LandauDamping/Limit/RegLicence/Numerical.lean
import_path: LandauDamping.Limit.RegLicence.Numerical
namespace: LandauDamping
dependency_layer: Asymptotics
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: thm:P14-main
    declaration: exists_regProfileSolution_numericalFields_of_classes
    status: partial
    divergence: "The energy clause at a single time, with two Sobolev consequences obtained
      by weight domination under pmidAdmissible. All data and smallness assumptions now use
      the original P; no extra velocity moment is required. The theorem inherits the energy
      constructor's disclosed data-class divergences. Forcing measurability and signed-pairing
      integrability are derived internally by the global-data constructor. Source changes
      are not yet Lean-verified."
  - label: thm:P14-main
    declaration: exists_regProfileSolution_uniformNumerical_of_classes
    status: partial
    divergence: "The theorem above with its constant raised to `Limit.regUniformConst`, the maximum
      of the retained-moment energy budget `2 K_E eps0` with the equilibrium's own `X_mid` and
      `X_low(q0+1)` norms, so that the two equilibrium-side numerical fields of
      `Limit.RegClassResidual` hold as well. Same divergences as that theorem; the raised constant
      is weaker than the label's `2 K_E eps0` and is stated as such."
tags:
  - landau-damping
  - p23
  - epsilon-limit
  - reg-profile
  - moment-range
  - energy
  - constants
---

# `LandauDamping/Limit/RegLicence/Numerical.lean`

## Main theorems

- `RegProfileSolution.ofExtraMoment` — a solution at `Limit.extraMomentParameters P` **is** a solution at `P`.
- `gevreyNormB_extraMomentParameters` — the `𝓔ᴮ` surrogate norm does not move under the shift (`rfl`).
- `EquilibriumClass.extraMoment` — nor does the equilibrium class (`rfl` on every field).
- `topEnerConst`, `topEpsStar`, `regUniformConst` — the three named ε-free constants, with their positivity and domination lemmas.
- `exists_regProfileSolution_numericalFields_of_classes` — `henerTop`, `hener`, `hbound`, `hboundMid` and `hfinTop` at an ε-free constant.
- `exists_regProfileSolution_uniformNumerical_of_classes` — the same, raised so that `hf0bound` and `hf0boundOne` come for free: **all six** `M`-carrying fields of `Limit.RegClassResidual` at one scale-free `M`.

## Mathematical role

The numerical constructor now runs the existing retained energy budget at `P` itself.
The trace correction reduces the field's demand to degree `d / 2 + 2`, contained in the
public moment budget. No shifted initial class, Gevrey datum, or smallness hypothesis remains
in either numerical constructor. The named constants now use the original parameters.

## Compatibility notes

The legacy shift transport helpers remain available but are not used by this construction.
Forcing measurability and signed pairing integrability are no longer antecedents.
Source implementation only; Lean verification remains deferred.

## Deferred tasks

`MATH-R8-epsilonlimitsetup-uniform-regclass`, `MATH-P15D-regclass-globaldata`, and
`DEC-P23-headline-licences` remain open for final construction/scale-window wiring.

## Compatibility notes (R10, 2026-09-10)

One conclusion was added to the existential(s) here by the R10 global/public assembly packet:
the horizon-uniform Gevrey envelope of the constructed profile **and of its right-hand side**,
in the shape `Limit.gevWindowRhs_of_solution` returns. It was available all along —
`Limit.exists_regProfileSolution_globalData13_unconditional`'s `EnvBound` and radius-free
`GevBound` clauses are bound in `Limit.exists_globalData_of_classes`'s own proof and were
consumed and dropped — and it is threaded outward here so that
`Limit.exists_regClassFamily_uniform_of_classes` can export it. Its consumer is
`Limit.regEnergyInput_of_gevWindowRhs`, which is what makes the pair energy input derivable at
the padded scale family of `Limit/EpsilonLimit/ZeroPad.lean`. No hypothesis changed and no other
conclusion changed.
