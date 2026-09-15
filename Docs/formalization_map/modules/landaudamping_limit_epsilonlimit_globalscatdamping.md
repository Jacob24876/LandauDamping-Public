---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalScatDamping.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalScatDamping
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: thm:P15-damping
    declaration: GlobalEquationFamily.damping_of_scatteringData
    status: partial
    divergence: >-
      The estimate is stated for the pinned Fourier coefficient carrier rather than a separately
      reconstructed physical density and field. The fixed `<t>^(-2b/3)` rate agrees with the
      source's P15 damping display.
  - label: eq:P15-damping-concl
    declaration: GlobalEquationFamily.damping_of_scatteringData
    status: partial
    divergence: >-
      The displayed norm inequality is read on the pinned coefficient carrier rather than the
      separately reconstructed physical density and field; its fixed `<t>^(-2b/3)` rate agrees
      with the source.
tags:
  - epsilon-limit
  - r12
  - damping
  - scattering-data
---

# `LandauDamping/Limit/EpsilonLimit/GlobalScatDamping.lean`

## Main theorem

- `GlobalEquationFamily.damping_of_scatteringData` — applies P15's generic damping theorem to a
  scattering bundle pinned to `H.scatCoeff`, recovering the endpoint derivative from the global
  trace theorem and the required polynomial Sobolev summability from `ScatteringData.hstream`.

## Mathematical role

The wrapper removes two assembly obligations from public consumers. The right derivative at zero
comes from `GlobalEquationFamily.hasDerivWithinAt_scatCoeff_trace_zero`; the plain Sobolev series is
dominated termwise by the bundle's streaming Gevrey series using `qAdmissible P q`.

## Source resolution

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, lines 1327–1330
(`thm:P15-damping`, `eq:P15-damping-concl`).
