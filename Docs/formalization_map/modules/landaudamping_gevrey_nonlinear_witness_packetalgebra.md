---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/PacketAlgebra.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.PacketAlgebra
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - temperate-growth
  - schwartz-space
  - sobolev-gevrey-weight
  - conjugate-symmetry
---

# P08 Stage C slice S11a -- finite sums of packets, and the two missing realness closures

Slices S4-S10 close the finite-mode Gaussian packet under everything `Nonlinear.MainData` applies
to a *single* object. The datum needs two more things.

**Finite sums.** `MainData`'s transport equations read `L u = sum_j F_j . D_t,j u`, a sum over the
`d` components and -- once the field is expanded into its two conjugate modes -- over the field's
mode set as well. Nothing in slices S4-S10 adds two packets.

**The realness closures.** `MainData`'s `hureal` is stated at `ulift gamma`, which at the witness
is the lift of `B w_gamma = B(v^gamma S_eps f)`, so the conjugate symmetry of the base has to
survive `Packet.velMul` and `Packet.weight`. Slice S6 proved it survives only `Packet.mulSymbol`,
and recorded the gap as `MATH-P08-witness-conj-srcft`.

**No `alignment:` rows.** No labelled statement is formalized here; every declaration is a helper.

## Main definitions

- `finsetSum` -- a finite sum of Gaussian profiles at a common width.
- `sum` -- a finite sum of packets: mode sets united, profile families added.
- `constMul` -- a constant multiple of a packet, as the multiplier image at a constant symbol.

## Main theorems

- `hasTemperateGrowth_finsetSum` -- temperate growth survives a finite sum.
- `finsetSum_mu_apply`, `finsetSum_toSchwartz_apply` -- the sum's symbol and Schwartz map.
- `toVel_constMul`, `toVel_of_mu_add`, `toVel_of_mu_eq_zero`, `toVel_finsetSum` -- the velocity side of a constant multiple, of a two-term split, of the zero symbol, and of a finite sum.
- `ext_mu` -- two profiles with the same symbol are equal; the growth field is a `Prop`.
- `mixedBracket_neg_left`, `sobolevGevreyWeight_neg_left` -- **the weight is symmetric under negating the mode against the frequency**, which is what carries conjugate symmetry through `weight`.
- `conj_velMonomial` -- the velocity monomial is real-valued.
- `coeFn_elt_of_subset`, `lift_eq_sum_of_subset` -- a packet's representative and lift, written over any larger finite mode set.
- `coeFn_finset_sum` -- the representative of a finite sum of `L2` classes.
- `sum_S`, `sum_Φ`, `elt_sum`, `lift_sum` -- the sum's mode set, profile family, element and lift.
- `ext'` -- two packets with the same mode set and profile family are equal.
- `constMul_S`, `constMul_Φ`, `mulSymbol_constMul`, `dt_constMul`, `lift_constMul`, `elt_constMul` -- the constant multiple's data, its commutation with every multiplier image and with `D_t`, and its lift and element.
- `toSchwartz_neg_of_real`, `real_of_toSchwartz`, `real_of_toVel` -- realness read on the Schwartz maps and on the velocity functions, in both directions.
- `Real.velMul` -- **realness survives multiplication by a velocity monomial**.
- `Real.weight` -- **realness survives the Sobolev-Gevrey weight**, at arbitrary Gevrey radius.
- `Real.constMul` -- realness survives a real constant multiple.

## Mathematical role

The two realness closures go through **opposite sides of the transform**, and that is the whole
content of the module. `Packet.weight` acts on the symbol side, so its closure is read there:
`W(-k, eta) = W(k, -eta)` because the weight sees its arguments only through the mixed bracket,
which sees them only through their norms. `Packet.velMul` acts on the *velocity* side, where
multiplication by the real monomial `v^gamma` visibly commutes with conjugation, so its closure is
read there and crossed back with `AnalysisBase`'s `srcFtCLM_conj`.

Crossing back is why this module states the two `real_of_...` **converses** and not just the
forward directions slice S7 needed. Without them the `velMul` closure would have to be pushed
through the whole multi-index derivative fold -- which is exactly the work slice S4's structure
docstring records as the reason conjugate symmetry is a predicate and not a field of `Packet`.

`Packet.elt_sum` and `Packet.lift_sum` are the same statement at the two levels the drift layer
needs: `elt_sum` for the a.e. naming equations, `lift_sum` for the pointwise identities
`RegularizedVP`'s gates are stated at.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness/Transport.lean` (the transport is a double finite sum) and
`LandauDamping/Gevrey/Nonlinear/Witness/Data.lean` (the realness chain).

## Compatibility notes

`Packet.constMul` is *defined* as `Packet.mulSymbol` at the constant symbol rather than as a
separate constructor, so `Packet.isMultCoeff_mulSymbol` and `Packet.Real.mulSymbol` apply to it
unchanged and only the commutation lemmas are new.

`mixedBracket_neg_left`, `sobolevGevreyWeight_neg_left`, `conj_velMonomial`,
`hasTemperateGrowth_finsetSum` and the whole `GaussProfile.finsetSum` block mention no
Landau-damping object and are stated in the `CylinderFourier` namespace; they are promotion
candidates under the scheduled `PROM-P08-base` batch, the same arrangement
`Witness/ProfileDeriv.lean` used before that batch delivered it to
`AnalysisBase/HarmonicAnalysis/GaussProfileDeriv.lean` on 2026-08-09. *(This sentence named
`Witness/ProfileDeriv.lean` as a still-resident example until then; it is the precedent, not a
sibling, now.)*

## Deferred tasks

- `Real.velMul` and `Real.weight` are the two closures
  `MATH-P08-witness-conj-srcft` still owed after slice S7 paid the other two. The entry's
  remaining clause is discharged; what is **not** claimed is realness under the transport, which
  the datum does not need (`hureal` is stated at `B w_gamma`, and no transport occurs in that
  chain). <!-- MATH-P08-witness-conj-srcft -->
