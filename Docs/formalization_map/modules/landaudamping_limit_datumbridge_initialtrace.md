---
module_path: LandauDamping/Limit/DatumBridge/InitialTrace.lean
import_path: LandauDamping.Limit.DatumBridge.InitialTrace
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: profileReconstruction_physCompetitorFamily_zero_eq
    status: proved
tags:
  - datum-bridge
  - inversion
  - physical-side
---

# The datum bridge, Layer F — the initial trace is the literal `h_in`, at every position

## Main theorems

- `hasMixedGevreyDecay_physCompetitorFamily_zero` — the datum's zeroth coefficient field is in the
  joint Gevrey decay class, from `PhysicalInitialDatum.gevBound` at the zeroth moment.
- `profileReconstruction_physCompetitorFamily_zero_eq` — **the datum summand of the public
  initial-trace clause is the literal `h_in`**, at every position and every velocity.

## Mathematical role

The public assembly theorems spell their initial-trace clause with the datum summand as
`ν_d⁻¹·profileReconstruction (f^in 0) x v`. At the datum family `Limit.physCompetitorFamily h_in`
that summand is `h_in x v`.

`Limit.ae_profileReconstruction_physCoeff_of_floors` gives the inversion at almost every position
only — `Limit.MemPhysHkEll` controls the datum on the product, so a fixed position fibre is
controlled off a null set (`MATH-R10-inversion-everywhere-z`). The upgrade here is not a
sharpening of that lemma: both sides are continuous and `2π`-periodic, so
`Limit.eq_of_ae_boxMeasure_of_continuous_of_periodic` promotes the identity to every position. The
left-hand side's continuity is `Limit.continuous_profileReconstruction_position`, whose input is
the datum's **joint Gevrey envelope** — the one thing this bridge has that a bare `MemPhysHkEll`
competitor does not. So the Gevrey hypothesis is what buys the quantifier.

## Downstream users

`LandauDamping/Book/PublicAssembly/PhysicalTrace.lean`.
