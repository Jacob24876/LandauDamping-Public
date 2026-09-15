---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Transport.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Transport
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - transport
  - fourier
  - electric-field
  - schwartz-space
---

# P08 Stage C slice S11b -- the transport `L` on a finite-mode Gaussian packet

`Nonlinear.MainData` names its objects by four shapes of equation. Slice S6 closed the packet
class under three of them and **filed the fourth**: the transport

`L u (z, v) = sum_j F_{eps,j}(t, z + t v) . D_t,j u (z, v)`

is the blueprint's item V33(d), and `MATH-P08-witness-transport` records that it was not built.
This module builds it. It is the prerequisite of `MainData`'s `hLg`, `hLw`, `hLBWfield` and `hFw`,
hence of the datum itself.

**No `alignment:` rows.** No labelled statement is formalized here; every declaration is a helper.

## Main definitions

- `toVel_translate` -- the velocity side of `AnalysisBase`'s `translate`.
- `modeChirp` -- the image of a packet under `c . e_e(x) . e^{i t <e, v>}`, at the price `tau -> tau/2`.
- `witT` -- the witness field's mode set `T = {l0, -l0}`.
- `fieldMul` -- multiplication by the `j`-th component of the transported witness field.
- `transport` -- **the transport `L`**, the fourth naming shape of `MainData`.

## Main theorems

- `toVel_translate_apply` -- translating the Fourier-side profile by `c` multiplies its velocity function by the chirp `e^{i<c,v>}`.
- `modeChirp_S`, `modeChirp_Φ` -- the chirped image's mode set and profile family.
- `toSchwartz_modeChirp`, `toVel_modeChirp` -- its coefficient and its velocity function, pointwise.
- `coeFn_modeChirp`, `lift_modeChirp` -- its defining certificate, a.e. and pointwise on the cover.
- `coeFn_fieldMul`, `lift_fieldMul` -- **`MainData`'s `hFw`**, and the summand of `hLg`/`hLw`/`hLBWfield`.
- `coeFn_transport`, `lift_transport` -- **the transport's defining certificate**, a.e. and pointwise.
- `isBoxLift_boxLift` -- a packet's lift to the `2 pi` cover is a box lift of its own element.
- `skewIntegrand_boxLift` -- **the skew integrand at a packet's lift is the lift of the transported packet**, which is what `MainData`'s `hLBw` and `htransport` are read through.

## Mathematical role

**Why the class survives the transport, and what it costs.** The transported field is
`fieldOfCoeff Ehat (x + torusShift (t v))`. Two landed facts turn that into something the packet
class absorbs. `mFourier_apply_add` and `mFourier_torusShift` split the character of the field's
mode `e` into a **position** factor `e_e(x)` -- which shifts the packet's mode set by `e` -- and a
**velocity chirp** `e^{i t <e, v>}`, with no `2 pi`. Then `AnalysisBase`'s `srcFtCLM_chirpMul`
turns that chirp into a **translation** of the Fourier-side profile by `t e`, and
`GaussProfile.translate` absorbs the translation at the price `tau -> tau/2`.

So the transport costs exactly one halving of the Gaussian width and shifts the mode set by
`T = {l0, -l0}`. `0` is not in `T` (`fieldSymbol_zero`), which is what makes the mode shift
nontrivial -- and is the measured reason the profile mode set has to be closed enough to absorb a
shift by `+- l0` in both directions.

`D_t` contributes **no** chirp: `dtSymbol t k eta j = i(eta - t k)_j` is a temperate multiplier, so
`Packet.dt` is width-preserving. The transport therefore applies `Packet.dt` first and the field
second, and the whole ladder stays at three widths with no induction.

`Packet.skewIntegrand_boxLift` is where the drift layer meets the transport. `D_t` of the packet's
lift is the lift of `Packet.dt` (slice S7's `lift_dt`), the drift field is the free-transport
pullback of the witness's field (slice S8), and `boxToTorus` is additive with the velocity block
read through `torusShift` -- so the product is exactly `Packet.transport`'s lift, pointwise and
with no measure theory.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness/Data.lean` and
`LandauDamping/Gevrey/Nonlinear/Witness/Assemble.lean`.

## Compatibility notes

**Arbitrary `t`, of either sign and any size** (gate **G-T(a)**). Nothing in the module inspects
the size of `t`: it enters only as the scalar in the translation vector `t . l0`. The withdrawn
`t = 0` design would have made `Packet.modeChirp` a pure mode shift with no translation, and is
not used.

**Every statement holds at `l0 = 0`**, where the field symbol vanishes identically and the
transport image is the zero packet. No nonvanishing hypothesis appears.

`Packet.coeFn_modeChirp` and `Packet.lift_modeChirp` are proved independently rather than one from
the other, because the a.e. statement is what the naming equations need and the pointwise one is
what `IsBoxLift` needs, and deriving the second from the first is not possible.

## Deferred tasks

None. `MATH-P08-witness-transport` is **closed** by `Packet.transport` and
`Packet.coeFn_transport`, at arbitrary `t`, which is the free statement the entry asked for and
not the `t = 0` fallback. <!-- MATH-P08-witness-transport -->
