---
module_path: LandauDamping/Physical/SourceClassicalEndpoint.lean
import_path: LandauDamping.Physical.SourceClassicalEndpoint
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - endpoint regularity
  - Frechet derivative
  - closure
---

# Right-endpoint regularity for the physical solution

## Main theorem

- `EpsilonLimitEquationSetup.classicalSolutionSpaceFDeriv` — the explicit spatial derivative of the physical solution.
- `EpsilonLimitEquationSetup.hasFDerivAt_classicalSolution_space` — identifies that operator with the frozen-time Fréchet derivative.
- `EpsilonLimitEquationSetup.continuousOn_classicalSolutionSpaceFDeriv`, `EpsilonLimitEquationSetup.continuousOn_physicalEndpointFDeriv` — extend the spatial and PDE-determined full derivatives continuously to the closed horizon.
- `EpsilonLimitEquationSetup.physicalEndpointFDeriv_eq_classicalSolutionFDeriv` — identifies the PDE candidate with the constructed positive-time derivative.
- `EpsilonLimitEquationSetup.classicalSolution_eq_endpointFormula`, `EpsilonLimitEquationSetup.continuousOn_endpointProfileTerm`, `EpsilonLimitEquationSetup.continuousOn_classicalSolution_closed` — expose the reconstruction formula and prove its closed-slab continuity.
- `EpsilonLimitEquationSetup.contDiffOn_one_classicalSolution_closed`, `EpsilonLimitEquationSetup.contDiffOn_one_classicalSolution_Ico` — give joint physical `C¹` regularity through time zero, on the closed and forward half-open slabs.

## Mathematical role

The spatial derivative has a closed-slab continuity proof from the retained Gevrey bounds.  The
Vlasov equation determines its missing time component using the closed-continuous physical field.
On positive times derivative uniqueness and the Vlasov identity identify this candidate with the
constructed joint derivative.  The generic closure engine in
`AnalysisBase.Analysis.ContDiffClosure` then supplies the one-sided endpoint regularity.

## Deferred tasks

None.

## Main theorems

- `EpsilonLimitEquationSetup.physicalEndpointTimeDeriv` — The physical time derivative at the endpoint.
- `EpsilonLimitEquationSetup.physicalEndpointFDeriv` — The complete physical derivative at the endpoint.
