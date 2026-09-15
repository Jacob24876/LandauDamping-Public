---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/PacketOps.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.PacketOps
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - temperate-growth
  - multiplier
  - sobolev-gevrey-weight
  - gevrey
---

# P08 Stage C slice S6 -- the closure constructors of a Gaussian packet

`Nonlinear.MainData` ties ~45 `CylinderL2 d d` objects together by naming equations of four shapes:
multiplication of the velocity variable by a monomial `v^gamma`, application of a Fourier
multiplier with a temperate symbol, application of the Sobolev-Gevrey weight `B`, and the transport
`L`. This module closes the packet class under the first three, each with the certificate that
makes the corresponding `MainData` field exact.

**No `alignment:` rows.** No labelled statement is formalized here.

## Main definitions

- `mulSymbol` -- the image of a packet under a Fourier multiplier with an arbitrary temperate mixed symbol; width-preserving.
- `dt` -- the `D_t` image in one component, `mulSymbol` at the `dtSymbol` family; width-preserving, because `D_t` contributes no chirp.
- `weight` -- the `B` image, at the price `tau -> tau/2`, at **arbitrary Gevrey radius**.
- `velMul` -- the `v^gamma` image, at the **same** width.
- `Real` -- conjugate symmetry of a packet, as a predicate.

## Main theorems

- `hasTemperateGrowth_euclidCoordDerivX` -- one coordinate derivative preserves temperate growth.
- `hasTemperateGrowth_euclidCoordDerivFamily` -- every multi-index derivative does, by induction on the order.
- `hasTemperateGrowth_sepsSymbol_real` -- the regularizer symbol is a temperate multiplier, real-valued.
- `hasTemperateGrowth_sepsDerivSymbol_real`, `hasTemperateGrowth_sepsDerivSymbol` -- **the instantiation `AnalysisBase` records as owed to this repository**: every eta-derivative of the regularizer symbol is a temperate multiplier.
- `hasTemperateGrowth_dtSymbol` -- the `D_t` symbol is affine in the frequency, hence temperate.
- `mulSymbol_S`, `mulSymbol_Φ`, `weight_S`, `weight_Φ`, `velMul_S`, `velMul_Φ` -- the constructors' mode sets and profile families.
- `isMultCoeff_mulSymbol` -- the multiplier image has the multiplied coefficient, pointwise.
- `isDtCoeff_dt` -- the `D_t` family satisfies `IsDtCoeff`.
- `isWeightCoeff_weight` -- the weighted packet has the weighted coefficient, **at arbitrary Gevrey radius**.
- `srcCoeffIntegral_velMul`, `coeFn_velMul` -- the monomial image's coefficient, and the naming equation `u_gamma = v^gamma f` verbatim.
- `Real.mulSymbol` -- realness survives multiplication by a conjugate-symmetric temperate symbol.

## Mathematical role

Which `MainData` fields each certificate discharges:

- `coeFn_velMul` -- `hu`, `hw`, `hvaLg`, `hvaSepsLg`.
- `isMultCoeff_mulSymbol` at the regularizer symbol and its derivatives -- `hSepsfg`,
  `hSepsLg`, `hSepsu`, `hSepsBvaLg`, `hSepsLeft`, `hTout`, `hTin`, `hTBLw`, `hTBFw`.
- `isWeightCoeff_weight` -- all nine `hB*` fields.
- `isDtCoeff_dt` -- the `IsDtCoeff` bundles.

`Packet.weight` is the one constructor that costs width, and the only place a parameter restriction
appears: `0 <= s < 2`, which is `AnalysisBase`'s Schwartz-membership range for the weight times a
Gaussian. **`sigma` and the Gevrey radius are free in both signs.** The Sobolev-Gevrey weight is
*not* a temperate multiplier at nonzero Gevrey radius -- that is true and no lemma removes it --
and what `AnalysisBase`'s `GaussProfile.weight` says is that a Gaussian absorbs it. A consumer that
finds itself needing a zero Gevrey radius has taken a wrong turn; the register entry
`MATH-P08-gevrey-schwartz-multiplier` is closed and must not be reopened.

`hasTemperateGrowth_sepsDerivSymbol` is the only new analytic content of the slice.
`AnalysisBase`'s `GaussProfile.lean` page records it as owed *here*, because
`CoordSobolev.euclidCoordDerivFamily`, `iteratedCoordDerivX` and `toEuclid` live in this repository
and that library may not import them; the enabling lemma `Function.HasTemperateGrowth.lineDeriv` is
landed there. The induction is a strong induction on the order of the multi-index, peeling one
coordinate at a time with `CoordSobolev.euclidCoordDerivFamily_add_single`, never realizing the
multi-index as a word.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness/PacketRegularity.lean` and
`LandauDamping/Gevrey/Nonlinear/Witness/Lift.lean`.

## Compatibility notes

`Packet.mulSymbol` takes the symbol's temperate growth as a hypothesis rather than fixing the
symbol, so a single lemma covers the regularizer symbol, its derivatives and the `D_t` symbol. The
identification of `AnalysisBase`'s spelling of the regularizer symbol with `FieldTrace.sepsSymbol`
is `sepsSymbol_def`, an `rfl`.

`Packet.mulSymbol`, `Packet.dt` and `Packet.velMul` take no positivity hypothesis on the width:
they do not touch the Gaussian. Only `Packet.weight` takes one, because it splits it.

## Deferred tasks

- **`Packet.transport` (the blueprint's V33(d)) is built, and `MATH-P08-witness-transport` is
  CLOSED.** This bullet read "**`Packet.transport` ... is not built**" when this page was written
  at slice S6; slice S11b built it. `Nonlinear.Witness.Packet.transport` and its `coeFn` certificate
  `Packet.coeFn_transport` (`Gevrey/Nonlinear/Witness/Transport.lean`) are the transport `L` at
  **arbitrary real `t`**, the free statement of gate G-T(a), and the four naming equations this
  bullet listed as blocked -- `hLg`, `hLw`, `hLBWfield` and `hFw` -- are discharged at the datum by
  `Nonlinear.Witness.witnessMainData`. The assembly is the one the bullet predicted (`fieldOfCoeff`
  at a finitely supported family, `mFourier_torusShift` to split the character,
  `GaussProfile.translate` on the Fourier side); what it did not predict was finite sums of
  packets, which is `Witness/PacketAlgebra.lean`. Register: `MATH-P08-witness-transport`, closed
  2026-08-09. <!-- MATH-P08-witness-transport -->
- **The realness closure beyond `Packet.Real.mulSymbol` is still open, but the blockage this page
  originally recorded is gone.** When slice S6 landed, turning `Packet.Real` into the realness of
  the element's lift (`MainData`'s `hureal`) needed the conjugation law for the source-normalized
  velocity transform, and that law was measured absent from `AnalysisBase`, from this repository
  and from Mathlib. **`AnalysisBase` landed it (`CylinderFourier.srcFtCLM_conj`) while slice S7 was
  being written**, and `Witness/Lift.lean` spends it: `Packet.toVel_neg_of_real` crosses the
  transform and `Packet.ae_im_boxLift_eq_zero` discharges `hureal` at a `Packet.Real` packet. This
  bullet then read "What remains open is only the survival of `Packet.Real` under `Packet.velMul`
  and under the transport"; the `velMul` half was paid by `Packet.Real.velMul` and
  `Packet.Real.weight` (`Witness/PacketAlgebra.lean`), which is what makes a *constructed* datum's
  realness available (`Witness.witUliftPacket_Real`). **What remains open is only survival under
  `Packet.transport`**, needed by no datum built so far and by any future statement asserting the
  realness of `L g`, `L w_gamma` or `L B w_gamma`. Register: `MATH-P08-witness-conj-srcft`,
  restated 2026-08-09. <!-- MATH-P08-witness-conj-srcft -->
