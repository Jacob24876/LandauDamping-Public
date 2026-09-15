---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Pairing.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Pairing
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - plancherel
  - schwartz-space
  - gaussian
---

# P08 Stage C -- the witness packet pairing, read on the frequency side

`Nonlinear.calC` (`eq:P08-Cdef`) is an inner product in `CylinderL2 d d`. Everything this
repository knows about the nonvacuity datum, however, lives on the **frequency side**:
`Packet.srcCoeffIntegral_elt` gives the mixed coefficient pointwise and
`Packet.toSchwartz_transport` gives the transport's profile in closed form at every mode. This
module is the bridge: it turns `calC` at packet arguments into a **finite sum of frequency
integrals of explicit profiles**.

## Main definitions

None. Every declaration is a theorem.

## Main theorems

- `srcCoeff_ae_eq_toSchwartz` -- the `Lp`-based coefficient agrees a.e. with the packet's profile.
- `integrable_conj_mul_toSchwartz` -- the mixed product of two packets' profiles is integrable, at unequal widths.
- `tsum_integral_pairing` -- `eq:P08-plancherel` at packet data: `(2 pi)^d <P,Q> = sum'_k int conj(P_k) Q_k`.
- `inner_elt_eq_sum_integral` -- the same with the mode sum finite, over slot one's mode set.
- `calC_eq_sum_integral` -- `eq:P08-Cdef` on the frequency side, at three independent widths.

## Mathematical role

**Why not `Packet.inner_elt`.** `Packet.inner_elt` (`Witness/Packet.lean`) already pairs two
packets, but it requires both at the **same width** `tau`, and `calC` does not have that shape: it
pairs `B w_alpha`, a packet of width `tau/2`, against `B L w_alpha` and `L B w_alpha`, both of
width `tau/2/2`. `Packet.inner_elt_eq_sum_integral` is the cross-width replacement, and it is the
more useful statement anyway, because its summands are the profiles the datum is *defined* by
rather than `L^2` classes. A cross-width `Packet.inner_elt` was measured absent before this module
was written.

**The mode set the sum runs over.** The sum is over `P.S`, the mode set of the **slot-one** packet,
and never over `P.S cap Q.S`. For every transported object `Q.S` is strictly larger -- the
transport shifts the mode set by the field's `{l0, -l0}` -- and the extra modes are annihilated by
slot one, whose profile vanishes there (`Packet.toSchwartz_eq_zero`). Stating it at `P.S` is what
makes the witness computation's sum come out at `witS l0` rather than at an intersection that
would itself have to be computed.

**The normalization.** `(2 pi)^d` sits on the **left**, multiplying the inner product, exactly
where `plancherel_inner_sourceNormalized` puts it. No division and no `2 pi` appears in any
profile, so `MATH-P08-main-conditional`'s normalization convention is untouched by this module.
This was gate `C-3` of `_formalization/p08_calC_nonzero.blueprint.md`, branch `C-3-A`.

**Regime.** Every `d`, every `tau, tau' > 0`, every pair (triple) of packets. No summability or
integrability hypothesis is carried: the mode sums are `Finset` sums and every profile is Schwartz,
so `SchwartzMap.integrable` and `SchwartzMap.norm_le_seminorm` supply the two side conditions
`Integrable.bdd_mul` asks for.

## Downstream users

- `Witness/CommutatorProfile.lean` -- `calC_witness_eq_sum_integral`, which is `eq:P08-Cdef` at the
  exhibited datum, is `Packet.calC_eq_sum_integral` at `P := witBW`, `Q := witBLw`, `R := witLBW`.

## Compatibility notes

`Packet.calC_eq_sum_integral` states the identity with `calC` unfolded through `inner_sub_right`,
so it reads as one sum of *differences* of profiles rather than a difference of two sums. That is
the shape the real-integrand rewrite of `Witness/CommutatorProfile.lean` consumes.

## Deferred tasks

None. The four statements are unconditional in the packets and no clause of them is postponed.
