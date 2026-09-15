---
module_path: LandauDamping/Limit/GlobalData/PtwiseUniform.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseUniform
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: ptwise_density_and_field_bound_uniform_of_classes
    status: partial
    divergence: "`thm:MV`'s Landau-damping display for the electric field
      (`cleanLD.tex:146-148`) together with BMM's `lem:Ptwise`, at a constructed and pinned
      `(A, rho)`, with `C_HL`, `K` and `K_F` -- hence the threshold `eps_*` -- all bound BEFORE the
      regularization scale, so one and the same triple serves every `eps` in `(0,1]` below
      `eq:P13-eps0`. Narrower than the source on the counts
      `Limit.ptwise_density_and_field_bound_of_classes` already carries and which travel here
      without change -- equilibrium fibre measurability `hf0meas` remains explicit, while forcing
      measurability and forcing-pairing integrability are derived at the solution; the four admissible
      classes are carried; every regularized-construction departure of
      `Limit.barrier_regProfileHi` travels in; and the conclusion holds for ALMOST EVERY
      `t in (0,T]` where the source states every `t`, the null set being the constructed solution's
      Volterra identity `GlobalData13.hvolt` rather than anything in the estimate. It is also
      still the eps-REGULARIZED solution: this statement supplies the uniform constant, and the
      passage to the `eps -> 0` limit is `Limit/EpsilonLimit/UniformField/`."
tags:
  - density
  - field
  - pointwise-estimate
  - gevrey
  - landau-damping
  - r10
  - epsilon-uniform
---

# `lem:Ptwise` and the field display at an eps-free constant

## Main theorems

- `EquilibriumClass.G0_nonneg` — `0 <= EC.G0`, read off `hG0bd` at `zeta = 0`; the hypothesis the
  two defect constants need in order to be named before any bundle exists.
- `ptwise_density_and_field_bound_uniform_of_classes` — `exists C_HL K K_F, forall eps in (0,1]
  below `eq:P13-eps0`, exists A rho, …`: the same two bounds as
  `Limit.ptwise_density_and_field_bound_of_classes` with the three constants chosen once, before
  the scale.

## Mathematical role

`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` records why `thm:MV`'s field
clause did not travel to the `eps -> 0` limit, and it is explicit that the reason is **quantifier
order and not a missing convergence**: the coefficientwise convergence
`Limit.EpsilonLimitSetup.bareFieldCoeff_tendsto_limitFieldCoeff` was already landed, but
`Limit.ptwise_density_and_field_bound_of_classes` produces `C_HL`, `K` and `K_F` AFTER `eps` is
fixed, so there is no single constant to pass to the limit.

This module produces that constant. The re-derivation is the one `Limit/RegLicence/Numerical.lean`
performed on the density/energy side, moved to the pointwise column, and it has exactly three
moving parts.

1. **`C_HL` before the bundle.** `LandauDamping.global_bound_uniform` already binds P14's reaction
   constant outside the bundle quantifier; `PtwiseHeadline.lean` was calling the single-bundle
   `LandauDamping.global_bound`. Swapping them makes `B_rho = 2 K_rho` and `E = 2 K_E eps_*`
   scale-free, since every argument of `Density.KRho`, `LandauDamping.KEnerAt` and
   `Limit.epsStarAt` is built from `(d, P, C_W, gamma_W, f^0)` and `C_HL` alone.
2. **The bundle inside the pointwise constants.**
   `Limit.exists_ptwise_density_bound_of_globalData` and
   `Limit.exists_fieldPtSq_bound_of_globalData` now read `exists K, forall GD` rather than
   `forall GD, exists K`. The scale survived in their proofs only in
   `Density.CdefFlat P C_W' G_0 * eps * B_rho` and in
   `eps^2 * Density.KdefPt P C_W' G_0 * B_rho^2`, and both are spent against `eps <= 1`.
3. **`G_0` pinned.** Those two defect constants are read at the bundle's own Gevrey budget, so a
   scale-free name for them needs `GD.data13.G0 = EC.G0`. That equation is `rfl` at the
   construction and is now exposed by `Limit.globalData13_of_solution` and
   `Limit.exists_globalData_of_classes`.

`Limit.ptwise_density_and_field_bound_of_classes` is now this theorem read at one scale, so nothing
is duplicated and the fixed-`eps` statement is unchanged.

## What this does not do

It does not move the bound to the `eps -> 0` limit. Two things stood between this statement and the
limit when it was written, and both are named in the register entry's `trigger`:

* **the family.** This theorem EXHIBITS a solution at each scale (through
  `Limit.exists_globalData_of_classes`), whereas the limit machinery consumes the scale family
  `Limit.exists_regProfileFamily_of_classes` returns. That half is closed by
  `Limit/EpsilonLimit/UniformField/Family.lean`, using the supplied-solution form
  `Limit.globalData_of_solution_of_classes`.
* **the passage itself**, which is `Limit/EpsilonLimit/FieldDamping.lean`'s Fatou argument.

## Downstream users

`Limit.ptwise_density_and_field_bound_of_classes` (`PtwiseHeadline.lean`) is now a corollary;
`Limit.exists_uniform_fieldCoeff_bound_of_classes`
(`Limit/EpsilonLimit/UniformField/Bound.lean`) is the consumer that carries the constant to the
`eps -> 0` limit.

## Deferred tasks

None opened here. The `almost every t` reading is inherited and is recorded on
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-everywhere`.
