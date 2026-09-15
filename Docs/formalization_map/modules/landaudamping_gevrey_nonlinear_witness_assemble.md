---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Assemble.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Assemble
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - normalization
  - differential-operators
  - multiplier
---

# P08 Stage C slice S12a -- the six identities the datum's assembly needs

`Nonlinear.MainData` has about a hundred fields, and all but six of them are one lemma of slices
S4-S11 read at the right index. This module proves the six that are not, so that
`Gevrey/Nonlinear/Witness.lean`'s `witnessMainData` is a flat list of citations.

**No `alignment:` rows.** No labelled statement is formalized here; every declaration is a helper.

## Main theorems

- `descend_boxLift_witUliftPacket` -- **`MainData`'s `hBw`**: the two forced normalization scalars cancel and the descent of the witness's lift is exactly `B w_gamma`.
- `isBoxLift_skewIntegrand_witUlift` -- the skew integrand at the witness's lift is a box lift of the transported packet's element.
- `descend_skewIntegrand_witUlift` -- **`MainData`'s `hLBw`**.
- `coeFn_witLBW` -- **`MainData`'s `hLBWfield`**: the two scalars cancel again, this time inside an a.e. identity, so no constant survives.
- `isMultCoeff_witBSepsu` -- **`MainData`'s `hSepsLeft`**: `S_eps B u_gamma = B S_eps u_gamma`.
- `dtLiftFam_witWw` -- **`MainData`'s `hDtwLift`**: the `D_t` characterization at the velocity-weighted lift.

## Mathematical role

`isMultCoeff_witBSepsu` is the only one of the six with genuine content, and it is content the
blueprint did not price. It is **not** an instance of `Packet.isMultCoeff_mulSymbol`:
`B S_eps u_gamma` and `S_eps B u_gamma` are built by applying the Sobolev-Gevrey weight and the
regularizer symbol in **opposite orders**, so the two packets are different objects. On the
coefficient side both operations are multiplication by a scalar, so the identity is commutativity
of two complex numbers -- read through `Packet.srcCoeffIntegral_elt`, which is pointwise in
`(k, eta)` and is exactly what makes that reading legitimate.

The other five are bookkeeping about the two places `MainData` states something in a shape the
packet layer does not produce verbatim: the normalization scalars on the lift (three of them), and
the velocity-weighted lift `v^gamma . G` in `hDtwLift`, which
`Nonlinear.dtLift_velocityMonomial_mul` identifies with the lift of `w_gamma` by `rfl`.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness.lean`.

## Compatibility notes

Every statement here is at arbitrary `d`. The `0 < d` that the drift and transport gates carry
(`MATH-P08-witness-dim-positive`) is not needed by any of the six.

## Deferred tasks

None.
