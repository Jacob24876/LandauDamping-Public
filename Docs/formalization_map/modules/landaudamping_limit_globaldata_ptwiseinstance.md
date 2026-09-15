---
module_path: LandauDamping/Limit/GlobalData/PtwiseInstance.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseInstance
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - density
  - field
  - pointwise-estimate
  - gevrey
  - landau-damping
  - r6r7
---

# `lem:Ptwise` at the constructed solution — the wiring

## Main theorems

- `cdefFlat_nonneg`, `kdefPt_nonneg` — the two defect constants are nonnegative at a nonnegative
  Gevrey budget, read at the PINNED `G_0` rather than at a bundle's own, which is what lets them be
  named before any bundle exists.
- `nb_source_le_of_globalData` — `N_b[H](T) <= B_H eps0`, the Volterra source's `L^2`-in-time mass
  at the bundle, from the same four summand bounds `Density.assembly_flat` uses internally, at a
  `B_H` chosen BEFORE the bundle.
- `exists_ptwise_density_bound_of_globalData` — BMM's `lem:Ptwise` at the bundle:
  `rhoPtSq P GD.rhohat t <= K <t> eps0^2` for a.e. `t` in `(0,T]`, at a `K` chosen before the
  bundle.
- `exists_fieldPtSq_bound_of_globalData` — R7's characteristic-line field estimate at the bundle,
  uniform in `t`, at a `K_F` chosen before the bundle. This is the scale-free field constant R10's
  carrier (b) needs.

## Mathematical role

`Limit.ptwise_density_bound` (`PtwiseDensity.lean`) assembles BMM's pointwise density estimate from
five terms, three of which — the reaction term, the transport/remainder term and the
regularization defect — enter as explicitly shaped hypotheses `hreac`, `htr`, `hdef`. Each of the
three is proved (`Limit.rhoPtSq_THL_le`, `Limit.rhoPtSq_Tnl_le`, `Limit.rhoPtSq_Hdef_le`, put in
the required shape by `Limit.hreac_of_bounds` / `htr_of_bounds` / `hdef_of_bounds`), but until this
module nothing SUPPLIED them: the assembled bound was a true statement no declaration exercised,
which is the vacuity risk `_formalization/deferrals.yaml#MATH-R6R7-ptwise-column` stayed open on.

This module closes that residual. It instantiates `ptwise_density_bound` at
`LandauDamping.GlobalData` — the same bundle `LandauDamping.global_bound` (`thm:P14-main`)
consumes and `Limit.exists_globalData_of_classes` constructs, and the same object whose
`Rho_eps P rho T <= 2 K_Rho eps0` bound is already proved — discharging every hypothesis from the
bundle's own fields, exactly as `Limit.exists_densityImprovementAt_uniform` discharges the
`L^2`-in-time ones. Nothing is left abstract: the reaction, transport and defect terms are the
bundle's `THLf`, `Tnlf` and `Hdeff`, pinned to their defining formulas by `GlobalData13.hTHLf_eq`,
`hTnlf_eq` and `hHdeff_eq`; the regularizer is `Pieps * sepsSymbol`, a contraction by
`Density.norm_flatRegularizer_le_one`; the `|l|^2 |W(l)| <= C_W'` spelling comes from the bundle's
`hW'` through `Density.prefactorHyp_of_rpow`; and `hbddE` (P13's H37, not a field) is
`GlobalData.bddAbove_enerFun`.

`nb_source_le_of_globalData` exists because `ptwise_density_bound`'s background term is a resolvent
convolution `R*H` against the Volterra SOURCE `H`, so what it consumes is `N_b[H]`, not
`N_b[rho-hat]`. That estimate is `Density.assembly_flat`'s own, stopped one step before the
resolvent reduction:
`N_b[H] <= N_b[H^in] + N_b[T_HL] + N_b[T_nl] + N_b[H^def]`, each summand bounded by
`Density.Nb_Hin_flat_le`, `Density.Nb_THL_le`, `Density.Nb_easy_flat_le` and
`Density.Nb_defect_le` at the bundle.

## The two bootstrap inputs

Both consequences are stated GIVEN `Rho_eps(T) <= B_rho eps0` and `Ener_eps(T) <= E`, which is
precisely the pair `LandauDamping.global_bound` produces at the bundle (`B_rho = 2 K_rho`, and
`E = 2 K_E eps_*` after `eps0 <= eps_*`, both fixed before `eps0`). They are hypotheses here so
that this module does not repeat the closure; `Limit.ptwise_density_and_field_bound_of_classes`
(`PtwiseHeadline.lean`) discharges them.

## Constants, and why the bundle is quantified INSIDE the existential

The constants `K` are bound BEFORE `eps0`, before `T` and — since R10's field-damping carrier
packet — before the bundle itself. They depend on `(d, P, C_R, gamma, C_W, C_W')`, on the Gevrey
budget `G_0` the bundle is PINNED to (`GD.data13.G0 = G_0`), and on `B_rho` and `E`. Every one of
those is a datum-side quantity: none moves with the regularization scale. So the `eps0^2` on the
right is genuine and, in addition, one and the same `K` serves every bundle in the window.

The bundle's own scale appeared in the earlier form of these constants — in
`Density.CdefFlat P C_W' G_0 * eps * B_rho` and in `eps^2 * Density.KdefPt P C_W' G_0 * B_rho^2` —
and it is now spent against `eps <= 1` rather than carried. That single change is what turns
`forall GD, exists K` into `exists K, forall GD`, which is what
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b) needs: a field bound
whose constant is chosen before the scale, hence one that survives `eps -> 0`. The `G_0` pinning is
the other half of the change, and it is why `Limit.globalData13_of_solution` and
`Limit.exists_globalData_of_classes` now expose `GD.G0 = EC.G0`.

## Divergence from the source: `a.e. t` where BMM says every `t`

BMM states `lem:Ptwise` at EVERY `t` in `[0,T*]`. The conclusion here holds for ALMOST EVERY `t` in
`(0,T]`. The null set is not in the estimate — all five terms are bounded at every `t`, and
`rhoPtSq_Hin_le`, `rhoPtSq_resConv_le`, `rhoPtSq_THL_le`, `rhoPtSq_Tnl_le` and `rhoPtSq_Hdef_le`
are all pointwise-in-`t` statements — it is in the Volterra equation: `GlobalData13.hvolt`
(P13's H23) states the density's own Duhamel identity only `forall^ae t`, so
`Volterra.Resolvent.volterra_solve` returns the resolvent form `rho-hat = H + R*H` only
`forall^ae t`. No stronger form of that identity exists anywhere in this repository, at the bundle
or at the solution, so this is the strongest available reading and not a choice made here. Since
`LatticeVec d` is `Fin d -> Z` and hence countable, the mode-wise null sets union to one
(`MeasureTheory.ae_all_iff`) and the statement carries a single
`forall^ae t in volume.restrict (Set.Ioc 0 T)`.

## Source correspondence

BMM, arXiv:1311.2870, `lem:Ptwise` (`:1802-1912`), and `cleanLD.tex` `thm:MV` (`:142-153`) for the
field clause. The label-by-label table, with the difference each Lean statement carries, is on
`landaudamping_limit_globaldata_ptwisedensity.md` under "Source correspondence"; the reason it is
prose rather than an `alignment:` block is
`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration` (BMM has no tex in this
repository, so `scripts/check_labels.py` cannot resolve its labels). This module adds no new source
label of its own: it is the instantiation of statements already tabulated there.

## Landed-statement edit

`Limit.rhoPtSq_resConv_le` and `Limit.ptwise_density_bound` previously asked
`hHfin : forall k, NbSqMode P T H k /= top`, at EVERY mode including `k = 0`. Their proofs use it
only at nonzero modes (the `rhoPtSq` sum is over the punctured lattice), and no bound on `H(t,0)`
exists at the bundle — `Volterra.Resolvent.Nb` is itself a punctured-lattice quantity, so nothing
constrains the zero mode. Both binders are now `forall k, k /= 0 -> ...`, a strict weakening of the
hypothesis; the conclusions and every proof step are unchanged, and both theorems had no consumers
outside this packet.

## Downstream users

`Limit.ptwise_density_and_field_bound_uniform_of_classes` (`PtwiseUniform.lean`), which composes
these with `Limit.exists_globalData_of_classes` to remove the `GlobalData` hypothesis while keeping
the constants outside the scale quantifier;
`Limit.ptwise_density_and_field_bound_of_classes` (`PtwiseHeadline.lean`) is that theorem read at
one scale. R6's scattering upgrade is the other intended consumer and is not started.

## Deferred tasks

None opened here. This module is what
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`'s trigger asked for, and the `a.e.`
reading above is the one place it does not reach the source's own quantifier — recorded there.

## R12 Packet B bundle radius interface (2026-09-13)

The three bundle consumers quantify mu, require GD.data13.lamin <= mu <= P.lam1, and consume SmallDataAt P mu. The active constructor supplies the lower inequality from its lamin = lam' pin; arbitrary bundles remain generic.
