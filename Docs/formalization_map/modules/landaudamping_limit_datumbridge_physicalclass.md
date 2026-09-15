---
module_path: LandauDamping/Limit/DatumBridge/PhysicalClass.lean
import_path: LandauDamping.Limit.DatumBridge.PhysicalClass
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: MemPhysSchwartz
    status: partial
    divergence: >-
      The source's datum binder is "every smooth `h_in` on the phase space" together with a
      displayed Gevrey `L²` bound truncated at `|α| ≤ m`; `MemPhysSchwartz` asks membership in
      `Limit.MemPhysHkEll K L` at **every** pair of orders, i.e. every velocity moment of every
      derivative in `L²(Q_d × ℝ^d)`, with no truncation. The all-order reading is forced by
      `Limit.MomentData.hinsm` and `.hinenv`, which are quantified over every multi-index; it is
      the pre-approved GATE P20b-B, register entry `DEC-P20b-data-allorder`.
tags:
  - datum-bridge
  - physical-side
  - schwartz-class
---

# The datum bridge, Layer B — "smooth `h_in`" at every order

## Main definitions

- `MemPhysSchwartz` — `Limit.MemPhysHkEll K L u` at every pair of orders: the physical reading of
  the source's "every smooth `h_in`", at the all-order range `Limit.MomentData` quantifies over.

## Main theorems

- `velMonomial_add` — `v^{α+β} = v^α·v^β`.
- `physMoment_velMoment` — the `α`-th velocity moment of `v^β·u` is the `(α+β)`-th of `u`.
- `memPhysHkEll` — `MemPhysSchwartz` at one pair of orders.
- `contDiff_infty` — the joint function of a `MemPhysSchwartz` datum is `C^∞`.
- `velMoment` — **`MemPhysSchwartz` is closed under velocity moments**.
- `physCompetitorFamily_velMoment` — **the `β`-shift, absorbed into the physical datum**:
  `physCompetitorFamily (v^β·u) α = (−1)^{|β|}·physCompetitorFamily u (α + β)`.
- `norm_physCompetitorFamily_velMoment` — its `‖·‖` form.
- `isVelocityMomentFamily_physCompetitorFamily` — the naming identity at every multi-index.
- `contDiff_infty_physMomentCoeff_zero_fibre`, `contDiff_infty_physCompetitorFamily_fibre` — `C^∞` of the
  zeroth velocity-frequency fibre.
- `continuous_physCompetitorFamily_fibre` — continuity of every moment fibre.

## Mathematical role

Two things. First, it fixes the physical reading of the source's smoothness binder at the order
range the repository's datum bundles actually quantify over. Second — and this is what makes
Layer C short — it proves that the `β`-shift of `Limit.physCompetitorFamily u` is the competitor's
family of a *different physical function*, `v^β·u`, up to a unimodular constant. So no
shifted-family machinery (`Limit.isVelocityMomentFamilyOn_shift` and friends) is ever instantiated
in this bridge: the envelopes at `|β| > 0` are the `β = 0` theorems at a relabelled datum.

## Downstream users

`LandauDamping/Limit/DatumBridge/Datum.lean`.
