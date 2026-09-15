---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Packet.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Packet
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - fourier
  - tensor-product
  - schwartz-space
  - gaussian
---

# P08 Stage C slice S4 -- the finite-mode Gaussian packet and its mixed coefficient

A **packet** is a finite mode set `S` in the frequency lattice together with a family of
`AnalysisBase` Gaussian profiles vanishing off `S`. Its `L2` element is the finite sum of
elementary tensors `e_l (x) (Phi_l)^v`, and its source-normalized mixed coefficient is its profile
family, **pointwise in `(k, eta)`**.

Pointwise, not almost everywhere, is the whole reason the class exists: `IsMultCoeff`,
`IsWeightCoeff` and `IsDtCoeff` are stated for every `(k, eta)`, and the shifted frequencies
`eta - t k` they evaluate at are null sets for the `Lp`-based coefficient. An abstractly realized
`L2` element cannot meet them.

**No `alignment:` rows.** No labelled statement is formalized here. The labels this layer serves
(`thm:P08-main`, `prop:P08-decomp`) carry their rows on `Main/Data.lean`'s and `Main/Terms.lean`'s
pages, and the disclosure that nothing yet inhabits `MainData` is unchanged by this slice.

## Main definitions

- `Packet` -- a finite mode set plus a Gaussian profile family vanishing off it.
- `velLp` -- the `l`-th velocity leg, as an `L2` class.
- `eltTerm` -- the `l`-th elementary tensor, **named at `CylinderL2 d d`**.
- `elt` -- the packet's `L2` element, the finite sum of the elementary tensors.

## Main theorems

- `toSchwartz_eq_zero`, `toVel_eq_zero` -- a mode outside the mode set carries the zero Schwartz map and the zero velocity function.
- `elt_eq_sum` -- the element is that finite sum, definitionally.
- `coeFn_eltTerm`, `coeFn_eltTerm'` -- the two bridges across `cylinderMeasure = (torusMeasure).prod volume`, for the elementary tensor's representative.
- `coeFn_sum_eltTerm`, `coeFn_elt` -- the element is represented by the honest finite trigonometric sum with Schwartz velocity coefficients.
- `ae_slice_coeFn_elt` -- the same, sliced in the velocity variable, which is the form every coefficient computation consumes.
- `mFourierCoeff_finset_sum_mFourier_mul` -- the Fourier coefficient of a finite trigonometric sum is the Kronecker selection, with no summability hypothesis.
- `srcCoeffIntegral_elt` -- **the workhorse**: the packet's mixed coefficient is its profile family, pointwise in `(k, eta)`.
- `fiberCoeff_elt`, `integrable_fiberCoeff_elt` -- the fibre is the mode's velocity profile, and is `L1`.
- `profileSliceRegular_elt` -- `ass:P08-S` at the packet, with the `L1` bound uniform in the mode.
- `inner_eltTerm`, `inner_elt` -- two packets pair only through the intersection of their mode sets.
- `elt_ne_zero` -- a packet with one nonzero velocity profile on its mode set is a nonzero element.

## Mathematical role

`Packet.srcCoeffIntegral_elt` is **not** a rebuild of the single-tensor coefficient identity.
`Background.mixedCoeff_tensor` already proves that, in more generality: an arbitrary absolutely
summable position family against *one* velocity factor. What is new is that the velocity factor
**depends on the mode**. At a fixed velocity the packet's position slice is
`Background.torusSynthesis` of the *velocity-dependent* family `l -> (Phi_l)^v(v)`, which is
absolutely summable because it vanishes off a finite set, and
`Background.mFourierCoeff_torusSynthesis_mul` at `c = 1` collapses the mode sum.

`Packet.profileSliceRegular_elt` alone discharges all 24 `hreg*` fields of `Nonlinear.MainData`.

`Packet.inner_elt` is the lemma that exhibits the **single-mode trap**. The transport `L` shifts
modes by the field's mode set `T`, and `0` is not in `T` because `fieldSymbol W rho 0 = 0`; so a
witness carried on one mode has all four terms of `eq:P08-decomp` annihilated by orthogonality.
That is the measured reason the recommended profile mode set is `{0, +-l0, +-2 l0}` and not a
single mode.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness/PacketOps.lean`,
`LandauDamping/Gevrey/Nonlinear/Witness/PacketRegularity.lean` and
`LandauDamping/Gevrey/Nonlinear/Witness/Lift.lean`.

## Compatibility notes

`cylinderMeasure d d` and `(torusMeasure d).prod volume` are definitionally equal (`rfl`) but are
different *terms*, so the `Lp` coercion and inner-product instances they carry are not syntactically
equal: `rw` with `ProductL2TensorDensity.coeFn_tprodL2` or `inner_tprodL2` **fails** on a goal
stated at `CylinderL2 d d`. `Packet.eltTerm` names the tensor at `CylinderL2 d d` once, and
`Packet.coeFn_eltTerm` / `Packet.inner_eltTerm` are the two bridges, each proved by `exact` (which
checks definitional equality) rather than by rewriting. Everything downstream uses the bridges.
This is the same hazard class as the general-normed-space `rw` failure recorded in `AGENTS.md`.

**Conjugate symmetry is not a field of `Packet`, and that is a deliberate departure from the
approved blueprint's V24.** The blueprint carried `hneg : forall k, -k in S <-> k in S` and
`hconj : forall k eta, (Phi (-k)).mu eta = conj ((Phi k).mu (-eta))` as structure fields. Measured
consequence: every closure constructor of `PacketOps.lean` would have to *discharge* them, and for
`Packet.velMul` that means proving `d^gamma (conj . Phi . neg) = (-1)^{|gamma|} conj . (d^gamma Phi)
. neg` through the whole coordinate fold -- work nothing in S4-S6 consumes, because realness is
needed only for `MainData`'s `hureal`, at the lift, in slice S7. They are
`Nonlinear.Witness.Packet.Real` instead, a predicate in `PacketOps.lean`, which is strictly more
general and is the shape the blueprint's own V35 gives them.

## Deferred tasks

- `integrable_fiberCoeff_elt` fires the register entry `MATH-P08-Seps-fibre-L1`: an
  `Integrable (fiberCoeff Psi k)` is now proved **at packet data**. It stays open for an element
  produced by an abstract bounded-multiplier realization, which is the case
  `Gevrey/Nonlinear/SepsWitness.lean` cannot discharge.
