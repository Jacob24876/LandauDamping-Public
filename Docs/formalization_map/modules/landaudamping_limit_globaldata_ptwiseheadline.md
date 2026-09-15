---
module_path: LandauDamping/Limit/GlobalData/PtwiseHeadline.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseHeadline
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: partial
tags:
  - density
  - field
  - pointwise-estimate
  - gevrey
  - landau-damping
  - r6r7
---

# `lem:Ptwise` and the field estimate with no `GlobalData` hypothesis

## Main theorems

- `ptwise_density_and_field_bound_of_classes` — for every `T > 0` and every `eps0` in
  `(0, eps_*]` with `SmallData` at the given datum, and for a.e. `t` in `(0,T]`,
  `rhoPtSq P rho t <= K <t> eps0^2` and
  `sum_{k/=0} e^{2 lam2 <k,kt>^s} E(k)^2 <= K_F eps0^2`, at an EXHIBITED and PINNED `(A, rho)`.

## Mathematical role

`Limit.exists_ptwise_density_bound_of_globalData` and
`Limit.exists_fieldPtSq_bound_of_globalData` (`PtwiseInstance.lean`) hold at a
`LandauDamping.GlobalData` bundle. This module composes them with
`Limit.exists_globalData_of_classes` — item J3, which EXHIBITS such a bundle from the admissible
classes alone — exactly as `Limit.global_bound_of_classes` composes `thm:P14-main` with the same
item, and at the same bundle, so the `(A, rho)` here is literally the one `thm:P14-main`'s three
bootstrap bounds are proved at. The result is the first statement in this project in which BMM's
`lem:Ptwise` and `cleanLD.tex`'s characteristic-line field bound hold with no `GlobalData`
hypothesis.

The two bootstrap inputs `PtwiseInstance.lean`'s theorems ask for are discharged from
`LandauDamping.global_bound_uniform` at that same bundle: `B_rho = 2 K_rho` directly, and
`E = 2 K_E eps_*` from `Ener_eps(T) <= 2 K_E eps0` together with `eps0 <= eps_*`, which keeps `E`
— and hence `K` and `K_F` — free of `eps0`.

**Since R10's field-damping carrier packet this theorem is a corollary, not a construction.** Its
proof is `Limit.ptwise_density_and_field_bound_uniform_of_classes` (`PtwiseUniform.lean`) read at
the given `eps`; the uniform form binds `C_HL`, `K` and `K_F` before the scale, and what is lost
here is only the quantifier order. Nothing is duplicated between the two.

## Why the pinnings are part of the theorem

Exactly as in `Limit.global_bound_of_classes`. Without `A 0 = f_in` at every order, the
`eq:reg-profile` derivative clause, and `rho = densityTrace eps (A . 0)`, the all-zero family would
satisfy the conclusion (`_formalization/run_acceleration.md` §7; `Limit.scatteringData_zero` is
the live precedent). The constants `C_HL`, `K` and `K_F` are bound before `eps0`.

**No hypothesis relating `lam1` and `lam2` appears anywhere.** That constraint was a cost of the
retired `Limit.damping_modewise` route and is absent from this one.

## What remains conditional

Everything `Limit.global_bound_of_classes` discloses travels here unchanged and is not weakened or
discharged by anything in this module:

- the **three** analytic licences carried as explicit hypotheses — `hf0meas` (the equilibrium's
  fibrewise moment measurability, `MATH-P22-equilibrium-fibre-measurability`); forcing
  measurability and forcing-pairing integrability are derived at the constructed solution;
  a fourth, `hcconj` (the order-`0` reflection symmetry), was carried until 2026-09-05 and is now
  proved at the constructed solution rather than assumed — see
  `landaudamping_limit_globaldata_conjsym.md`;
- the regularized-construction departures of `Limit.barrier_regProfileHi`, `Limit.GevData`'s
  mode-uniform datum half, and `Limit.EquilibriumClass.hstar`'s weak-coupling threshold
  (`MATH-P10a-penrose-general`).

Read `landaudamping_limit_globaldata_headline.md` for the full list. Any sentence calling this
result unconditional is false; the correct sentence is *the `GlobalData` hypothesis is discharged*.

And one disclosure specific to this module: the conclusion holds for a.e. `t` in `(0,T]`, where
BMM's `lem:Ptwise` states every `t` in `[0,T*]`. The null set is not in the estimate but in the
Volterra equation — `GlobalData13.hvolt` gives the density's Duhamel identity only `forall^ae t`,
so `Volterra.Resolvent.volterra_solve` gives the resolvent form only `forall^ae t`, and no
stronger form exists anywhere in this repository. See
`landaudamping_limit_globaldata_ptwiseinstance.md`.

## Source correspondence

BMM, arXiv:1311.2870, `lem:Ptwise` (`:1802-1912`); `cleanLD.tex` `thm:MV` (`:142-153`), field
clause. The label-by-label table is on `landaudamping_limit_globaldata_ptwisedensity.md`, and it is
prose rather than an `alignment:` block for the reason recorded in
`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`.

## Downstream users

None yet. R6's scattering upgrade is the intended consumer of the density half; the field half is
`cleanLD.tex` `thm:MV`'s own field clause, whose remaining gap to the public theorem is
`_formalization/deferrals.yaml#MATH-MAIN-quantitative-endpoints`.

## Deferred tasks

None opened here.
