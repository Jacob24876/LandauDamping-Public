---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/PacketRegularity.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.PacketRegularity
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - schwartz-space
  - sobolev-gevrey-weight
  - integrability
  - summability
---

# P08 Stage C slice S5 -- the regularity classes `MainData` adds

`Nonlinear.decomposition_composed` carries only naming equations. `Nonlinear.MainData` carries
eight further hypothesis classes on top of them -- velocity moments, measurability of the fibres,
measurability of the mixed coefficient, and the square-integrability plus summability of the energy
and dissipation families -- and nothing in the repository discharged any of them at explicit data.
This module discharges all eight at a Gaussian packet.

**No `alignment:` rows.** No labelled statement is formalized here.

## Main theorems

- `integrable_pow_mul_norm_fiberCoeff_elt` -- every velocity moment of the fibre is integrable; discharges `hmomf`, `hmomg`, `hmomLg`, `hmomSepsLg`, at every order, so the moment order `m` is arbitrary.
- `aestronglyMeasurable_fiberCoeff_elt` -- discharges `hmeasf`, `hmeasg`, `hmeasLg`, `hmeasSepsLg`.
- `measurable_srcCoeffIntegral_elt` -- discharges `hmeasu`, `hmeasw`.
- `srcFourierVelocityMul_fiberCoeff_elt` -- the transform of the monomial times the fibre is the Schwartz map of the monomial-image packet, pointwise in the frequency.
- `energyFamily_elt_apply`, `dissipFamily_elt_apply` -- the energy and dissipation families at a packet **are** the Schwartz maps of weighted monomial-image packets.
- `memLp_energyFamily_elt`, `memLp_dissipFamily_elt` -- discharge `hmemE`, `hmemD`.
- `energyFamily_elt_eq_zero`, `dissipFamily_elt_eq_zero` -- both families vanish identically off the packet's mode set.
- `summable_fiberL2_energyFamily_elt`, `summable_fiberL2_dissipFamily_elt` -- discharge `hsumE`, `hsumD`.

The step that turns a statement about an `L2` class into a pointwise statement about a Schwartz map
is `Nonlinear.srcFourier_congr_ae` (`Gevrey/Nonlinear/DtBridge.lean`), reused rather than restated.

## Mathematical role

Every one of the eight classes reduces to the same fact: **the packet's fibre at a mode is a
Schwartz map, and the Sobolev-Gevrey weight times the source transform of the velocity monomial
times that fibre is again the Schwartz map of a Gaussian profile.** The first half is
`Packet.fiberCoeff_elt` (slice S4); the second is `GaussProfile.velMul` followed by
`GaussProfile.weight`.

The order matters and is not cosmetic. The monomial multiple of the fibre is Schwartz for
elementary reasons, but the Sobolev-Gevrey weight cannot be applied to a bare Schwartz map -- it is
not a temperate multiplier at nonzero Gevrey radius. It can be applied to a *Gaussian profile*, and
that is exactly what `AnalysisBase/HarmonicAnalysis/GaussProfileDeriv.lean` supplies. *(This line
read `Witness/ProfileDeriv.lean` until 2026-08-09, when that file was promoted unchanged into
`AnalysisBase` under `PROM-P08-base`; the declarations and their names are the same.)*

The dissipation family goes through `sobolevGevreyWeight_half_split`, which turns the extra
half-power of the mixed bracket into a weight at the shifted Sobolev exponent; no separate estimate
is needed.

The two `Summable`s are **finite sums**, not decay estimates: the packet's fibre vanishes off its
mode set, so the family has finite support and `summable_of_ne_finset_zero` applies. Nothing here
claims or needs decay in the mode.

## Downstream users

None yet; slices S9-S12 of the P08 nonvacuity programme are the consumers. (Slices S7 and S8 have
landed and consume `Witness/Packet.lean` and `Witness/PacketOps.lean` directly, not this module.)

## Compatibility notes

Arbitrary Sobolev exponent and arbitrary Gevrey radius, in both signs. The only parameter
restriction is `0 <= s < 2`, inherited from `AnalysisBase`'s Schwartz-membership range for the
weight times a Gaussian; it strictly contains `thm:P08-main`'s own `0 < s < 1`.

## Deferred tasks

None. The eight classes are discharged at the packet; what remains before `Nonlinear.MainData` is
inhabited is the transport (blueprint V33(d)), the descent and the drift layers (slices S9, S10)
and the datum itself (S11, S12). The lift and field layers (S7, S8) landed on 2026-08-09.
