---
module_path: LandauDamping/Limit/SourceApproximation/CoherentHeat.lean
import_path: LandauDamping.Limit.SourceApproximation.CoherentHeat
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-sigma-deriv
    declaration: ennMixedL2_directGevreyMul_sepsMomentTerm_le
    status: partial
    divergence: "This consumes the label's pointwise symbol bound at order gain zero and discards its polynomial decay."
  - label: eq:P08-vSeps-norm
    declaration: ennMixedL2_directGevreyMul_sepsMoment_le
    status: partial
    divergence: "The estimate is stated on the coefficient carrier under explicit fibrewise measurability, which the source's standing regularity assumptions supply implicitly."
  - label: eq:P08-vSeps-norm
    declaration: sqrt_weightedCoeffSq_sepsMoment_le_at_radius
    status: partial
    divergence: "The real-valued retained-order estimate explicitly assumes fibrewise measurability and finite weighted energy for the finitely retained family, conditions supplied implicitly by the source's standing regularity assumptions."
tags:
  - landau-damping
  - p08
  - source-approximation
  - coherent-heat
  - gevrey
  - coefficient-carrier
---

# `LandauDamping/Limit/SourceApproximation/CoherentHeat.lean`

## Main definitions

- `directGevreyMul` — direct multiplication by `sobolevGevreyWeight r mu s` at an arbitrary radius.

## Main theorems

- `enorm_directGevreyMul` — pointwise extended-norm formula for the direct weight.
- `aestronglyMeasurable_directGevreyMul` — fibrewise measurability is preserved by the direct weight.
- `ennMixedL2_directGevreyMul_mul_le` — an arbitrary bounded Fourier multiplier costs its uniform bound.
- `ennMixedL2_directGevreyMul_sepsMomentTerm_le` — one coherent heat Leibniz term has an epsilon-free bound.
- `ennMixedL2_directGevreyMul_sepsMoment_le` — the retained coherent heat moment estimate in `[0,∞]` at arbitrary radius.
- `ennMixedL2_directGevreyMul_sq` — square of the direct weighted mixed norm equals `weightedCoeffSq`.
- `ennMixedL2_directGevreyMul_ne_top` — finite weighted square implies a finite direct mixed norm.
- `sqrt_weightedCoeffSq_sepsMoment_le_at_radius` — the retained real weighted `L²` moment bound at arbitrary radius.

## Mathematical role

The Gaussian smoothing symbol and its velocity-moment Leibniz expansion are independent of the
Sobolev--Gevrey radius.  This module exposes that fact directly, rather than specializing through
the time-dependent radius `lam P t`.  The resulting constant `GammaConst d N` depends only on the
dimension and retained moment order and is uniform in the smoothing scale, radius, Sobolev order,
and Gevrey exponent.

## Compatibility notes

The finite reindexing uses the involution `gamma -> alpha - gamma` on `Finset.Iic alpha`; its
coordinatewise membership hypotheses justify both uses of `Nat.sub_sub_self`.  The real-valued
theorem spends finiteness only at the final `[0,∞]` to real conversion and assumes it only for the
finite retained family.

## Downstream users

Packet D may instantiate `mu` with the datum radius and `N` with its retained moment order before
constructing the source approximation.

## Deferred tasks

None.
