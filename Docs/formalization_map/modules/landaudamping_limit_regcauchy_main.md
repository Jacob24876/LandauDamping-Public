---
module_path: LandauDamping/Limit/RegCauchy/Main.lean
import_path: LandauDamping.Limit.RegCauchy.Main
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - energy
  - regularized-solution
alignment:
  - label: prop:P15-cauchy
    declaration: reg_cauchy_stability
    status: partial
    divergence: "The squared-energy Gronwall assembly and the source's qualitative Cauchy
      conclusion are proved with explicit constants and the honest combined remainder modulus.
      Item 22 now derives the combined remainder-pairing bridge from RegClass. The theorem retains
      only the disclosed RegEnergyInput fallback; the landed norm convention also contributes the
      displayed square-root moment-cardinality factor."
---

# Regularized Cauchy stability

## Main definitions
None.

## Main theorems

- `reg_cauchy_stability` — the full finite-moment squared-energy Grönwall argument for two
  regularized profiles, with the explicit combined remainder modulus.

## Mathematical role

Combines `reg_lin_pairing_le`, `RegEnergyInput`, and `sqXlow_le_gronwallBound`.  The proof derives
nonnegativity of every constant from `RegClass`, upgrades the linear time factor from `t` to `T`,
and performs the sum-of-norms versus root-sum-of-squares conversion exactly once.

## Downstream users

Blueprint items 25–26 and Layer E.

## Compatibility notes

The remainder seam is derived in `RemAssembly.lean` in the consumer-correct combined form
`full pairing ≤ linear pairing + 2*X*R`; its total pairing is split only after `L²` finiteness
has been established.

## Deferred tasks

- `MATH-P15D-energy-input` — construct the field-level squared-Sobolev derivative instead of
  carrying `RegEnergyInput`.

## Closed register entries

`MATH-P15D-remainder-pairing-bridge` was closed by `regRemainderInput_of_class` in
`RemAssembly.lean`.
