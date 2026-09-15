---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Lift.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Lift
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - periodicity
  - differential-operators
  - fourier
  - schwartz-space
---

# P08 Stage C slice S7 -- the packet's lift to the `2 pi` cover

`Nonlinear.MainData` states half of its hypotheses not about the `L2` class but about a **lift**:
a function on `Geometry.X d x Geometry.X d` that represents the class and on which
`CoordSobolev.shiftedVelocityDeriv` -- the honest differential operator `D_t = grad_v - t grad_z`
-- can act. This module builds that lift for a Gaussian packet and discharges every hypothesis of
`MainData` that is stated at the lift rather than at the class.

**No `alignment:` rows.** No labelled statement is formalized here; every blueprint item of this
slice carries `faithfulness: helper`. The labels the layer serves (`thm:P08-main`,
`prop:P08-decomp`) keep their rows on `Main/Data.lean`'s and `Main/Terms.lean`'s pages.

## Main definitions

- `lift` -- the packet's profile on the cylinder, the finite trigonometric sum with Schwartz velocity coefficients.
- `boxLift` -- its lift to the `2 pi` cover, which is `MainData`'s `ulift`.
- `dtLiftFam` -- the descent to the torus of `D_t` of the lift, written as the honest difference of the two legs.
- `dzFam` -- the descent to the torus of the `j`-th position derivative of the lift.

## Main theorems

- `boxToTorus_add_eq_add` -- the cover map is additive with both summands read through the cover; a corollary of the landed mixed-spelling `CylinderFourier.boxToTorus_add`.
- `zPeriodicLift_dtLift` -- **every** canonical lift is `2 pi`-periodic, for an arbitrary profile.
- `toVel_mulTemperate_dtSymbol` -- the `D_t` symbol on the velocity side is `d_{v_j} - i t l_j`.
- `lift_apply`, `boxLift_apply` -- the two defining formulas.
- `coeFn_elt_eq_lift` -- the packet's `L2` element is represented by its lift.
- `zPeriodicLift_boxLift` -- the period, at the packet.
- `lift_velMul` -- the lift of the `v^gamma`-image is `v^gamma` times the lift.
- `contDiff_boxLift`, `contDiff_one_dtLift_lift` -- the lift is `C^infinity`, and its `C^1` form.
- `euclidCoordDerivX_lift` -- the velocity leg of `D_t` at a packet.
- `coordDerivX_lift` -- the position leg, with the clean factor `i l_j` and **no `2 pi`**.
- `dtLiftFam_eq_shiftedVelocityDeriv` -- the descended family really is `D_t` of the lift.
- `lift_dt` -- the Fourier-multiplier picture of `D_t` and the differential-operator picture are the same object.
- `toVel_neg_of_real` -- a real packet's conjugate symmetry, moved across the transform to the velocity side.
- `conj_lift`, `im_lift_eq_zero` -- a real packet's profile is conjugation-invariant, hence real-valued.
- `im_boxLift_eq_zero`, `ae_im_boxLift_eq_zero` -- `MainData`'s `hureal`, pointwise and in its own a.e. shape.
- `dtBridgeRegular_lift` -- **the largest item of the slice**: the whole `DtBridgeRegular` bundle at packet data, with both bounds uniform in the component, the position and the velocity.
- `dtBridgeRegular_velMul_lift` -- the same at the velocity-weighted lift, which is the shape `hbridgew` states.

## Mathematical role

Which `MainData` fields each certificate discharges:

- `Packet.coeFn_elt_eq_lift` -- `hg`, `hgB`.
- `zPeriodicLift_dtLift` -- `hper`.
- `Packet.contDiff_one_dtLift_lift`, `Packet.contDiff_boxLift` -- `hGsmooth`, `hulift`.
- `Packet.dtLiftFam_eq_shiftedVelocityDeriv` -- `hDt`, `hDtwLift`, `hDtBLift`.
- `Packet.lift_dt` with `Packet.coeFn_elt_eq_lift` -- `hDtg`, `hDtwEl`, `hDtBW`.
- `Packet.dtBridgeRegular_lift`, `Packet.dtBridgeRegular_velMul_lift` -- `hbridgeB`, `hbridgew`.
- `Packet.ae_im_boxLift_eq_zero` -- `hureal`, at a `Packet.Real` packet.

**The period is derived, not chosen.** `Nonlinear.dtLift` reads its position argument through
`Internal.TorusBox.boxToTorus`, whose fibres are exactly the `2 pi`-lattice shifts, so
`ZPeriodicLift (2 * Real.pi)` holds of every `dtLift` and no property of the profile enters.
That is why `zPeriodicLift_dtLift` is stated for an arbitrary `G`, and it is what lets
`Gevrey/Nonlinear/Algebraic.lean` fix `P = 2 pi` rather than assert it.

**Where the `2 pi` does not appear.** The position leg of `D_t` differentiates
`e^{i <l, y>}` and returns `i l_j` with no constant: the `boxToTorus` normalization `x -> x/(2 pi)`
is precisely what cancels the `2 pi` that the character `e^{2 pi i <l, .>}` on `(R/Z)^d` would
otherwise contribute. The velocity leg differentiates a Schwartz map. Both are finite sums, which
is what makes the two `DtBridgeRegular` bounds uniform: each fibre is Schwartz hence bounded by its
own zeroth Schwartz seminorm, and the mode sum is a `Finset` sum.

`Packet.lift_dt` is the identity that keeps the two pictures of `D_t` in step. On the Fourier side
`D_t` is `Packet.dt`, a multiplier by `dtSymbol t k eta j = i(eta - t k)_j`; on the physical side it
is `shiftedVelocityDeriv`. `toVel_mulTemperate_dtSymbol` crosses between them through
`AnalysisBase`'s `srcFtCLM_lineDeriv` and the injectivity of `srcFtCLE`, with `dtSymbol_eq_sub`
splitting the symbol into its `eta`-linear and `k`-constant halves.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness/Field.lean`; slices S9-S12 of the P08 nonvacuity
programme are the remaining consumers.

## Compatibility notes

Arbitrary `t`, of either sign, stated free (blueprint gate **G-T(a)**). Nothing in the module
inspects the size of `t`: the position leg's factor is `i l_j` and the `t` enters only as the
scalar in front of it, so `t > 1` would be a strictly weaker statement for no saving.

`Packet.dtLiftFam` is *defined* as the difference of the two legs rather than as `D_t` of the lift,
so that `dtLiftFam_eq_shiftedVelocityDeriv` is a computation with a checkable right-hand side
rather than a definition dressed as a theorem.

`boxToTorus_add_eq_add` is a general fact with no Landau-damping content; it lives here because the
slice needed it and the cross-repository round trip is a scheduled batch (`PROM-P08-base`), the same
arrangement as `Gevrey/Background/Tensor.lean`.

**`coordDerivX_finset_sum` used to be the other example and is no longer declared here.** It was
**moved** (2026-08-14) to `Base/CoordSobolev/LeibnizProduct.lean` and generalized from `C` to an
arbitrary real normed space, because the general multi-index Leibniz rule landing there needed
exactly it and a second copy is the failure mode `HYG-P11-jbr-continuity` records one layer up.
`coordDerivX_lift` now calls `CoordSobolev.coordDerivX_finset_sum` (same explicit arity, so the
call site changed only by qualification), and this module gained
`import LandauDamping.Base.CoordSobolev.LeibnizProduct`. The promotion claim moved with the
declaration: it leaves `PROM-P08-base`'s pile and travels with `M-batch`/`M-4-pile`.

## Deferred tasks

- `Packet.dtBridgeRegular_lift` fires the register entry `MATH-P08-Seps-dtbundle`: a
  `DtBridgeRegular` bundle is now exhibited at packet data. The entry stays open, narrowed to
  non-packet data, and its `DtEnvelope` half is not this slice's. <!-- MATH-P08-Seps-dtbundle -->
- `zPeriodicLift_dtLift` is the lemma `MATH-P08-drift-period-cover` names as its own honest
  closure. <!-- MATH-P08-drift-period-cover -->
- `Packet.im_boxLift_eq_zero` is the first consumer of `AnalysisBase`'s `srcFtCLM_conj`. The
  register entry `MATH-P08-witness-conj-srcft` stays open, narrowed: what it still covers is the
  survival of `Packet.Real` under `Packet.velMul` and under the transport, neither of which this
  slice needs. <!-- MATH-P08-witness-conj-srcft -->
