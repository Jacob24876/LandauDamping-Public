---
module_path: LandauDamping/Limit/GlobalData/PtwiseReaction.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseReaction
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - density
  - pointwise-estimate
  - schur-test
  - gevrey
  - landau-damping
  - r6r7
---

# The reaction term, pointwise in time (`thm:P12-main` at a fixed time)

## Main theorems

- `enn_add_sq_le` — `(a+b)^2 <= 4(a^2+b^2)` on `[0,inf]`.
- `rhoPtSq_le_tsum_sq` — the fixed-time carrier bridge, `Density.Nb_le_lintegral_nu_sq`'s
  pointwise twin: a pointwise majorant of the weighted density coefficient at time `t` bounds
  `rhoPtSq` by that function's squared `ell^2_k` mass on the same time slice.
- `rhoPtSq_THL_le` — `thm:P12-main` at a fixed time:
  `norm(A T_HL(t))^2_{ell^2_k} <= <t> ((C0 + eps C1) N_b[rho](T) Ener_eps(T))^2` for `t in (0,T]`.
- `hreac_of_bounds` — its conclusion in `Limit.ptwise_density_bound`'s own `hreac` shape, given the
  two bootstrap inputs `N_b[rho](T) <= B eps0` and `Ener_eps(T) <= E`.

## Mathematical role

`Density.Nb_THL_le` (`thm:P12-main`) is the `L^2`-in-time reaction estimate
`N_b[T_HL](T) <= (C0 + eps C1) N_b[rho](T) Ener_eps(T)`. BMM's pointwise density bound
(`lem:Ptwise`, item `ineq:rhoPtReac`) needs the same estimate at one fixed time, at the cost of one
power of `<t>`. `rhoPtSq_THL_le` is exactly that: the same statement with `N_b` replaced by its
time slice, squared (because `Limit.rhoPtSq` is a squared `ell^2_k` mass while `N_b` is a norm),
and one factor of `<t>` paid.

**What changes, and what does not.** Steps 1, 2, 4 and 5 of `thm:P12-main` are reused verbatim: the
pointwise-in-`(t,k)` majorant `Density.THL_majorant_le`, the factoring of the `w`-integral
(`Density.lintegral_wfactor`, legitimate because both Schur factors are `w`-free), the two heat
integrals `Density.lintegral_thetaepsHeat_gevrey_le` and `..._moment_le`, and
`Density.Phiinfty_le_Ener`. Only Step 3 changes, and that is the whole content of this port: where
`thm:P12-main` integrates the carrier majorant over `t` and applies the `L^2`-in-time Schur test
`SchurTest.lintegral_TKbarE_sq_le`, this proof evaluates it at the fixed `t` and applies
`SchurTest.tsum_TKbarE_sq_le`, whose second factor is the pointwise-in-time column mass supplied by
`Echo.exists_colBoundPt_SchC` and `Density.exists_colBoundPt_RemK`.

The `<t>` enters in exactly one place: the reaction kernel's pointwise column mass is `C <t>`
(BMM `lem:ptwiseTimeResponse`). The remainder kernel's is a constant, padded to `C <t>` only so
that one factor covers both.

The `ell^2_k` triangle inequality of Step 3 is replaced by the cruder `(a+b)^2 <= 4(a^2+b^2)`; the
resulting `4` is absorbed into the two existential constants, so the statement's shape is
unaffected. Minkowski would give `2` instead and buy nothing.

The quantifier order is `Density.Nb_THL_le`'s and carries the same content: `C0` and `C1` are
functions of `(d, P, C_W')` alone, independent of `eps in (0,1]`, of `T`, of `t`, of `rho`, of the
coefficient family `A`, of `W` beyond its decay constant `C_W'`, and of the outer regularizer `r`.

## Source correspondence (prose, not an `alignment:` block)

| BMM label | line | Lean declaration | how the Lean statement differs |
| --- | --- | --- | --- |
| `ineq:rhoPtReac` | 1853 | `rhoPtSq_THL_le` | stated for THIS repository's reaction term `Density.THL` and its `<t>^{2b}`-weighted mass `Limit.rhoPtSq`, squared rather than as a norm; the source's `K_3`-type constant is the two existential constants of `thm:P12-main` (`C0 + eps C1`) rather than a closed form; the source's bootstrap input is the landed `N_b[rho](T)` and `Ener_eps(T)` rather than `ctrl:Boot` |

BMM rows are recorded as prose for the reason given on
`Docs/formalization_map/modules/landaudamping_limit_globaldata_ptwisedensity.md`
(`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`).

## Downstream users

`Limit.ptwise_density_bound`'s `hreac` hypothesis, which `hreac_of_bounds` now discharges from
landed material; and, through it, R6/R7 Stage B.

## Compatibility notes

`Density.Nb_THL_le` and `Density.assembly_flat_of_P12` are untouched. The two-constant form of the
constants is kept in `rhoPtSq_THL_le` — so that the `eps -> 0` reading of `rem:P12-eps0` stays
visible in the statement — and collapsed by `eps <= 1` only inside `hreac_of_bounds`, exactly as
`Density.assembly_flat_of_P12` collapses it in the `L^2`-in-time route.

`hreac_of_bounds` is purely arithmetic: no hypothesis on `t`, on the kernel, or on the solution
beyond the two bootstrap bounds. Its `K = ((C0+C1) B E)^2`.

## Deferred tasks

The transport/remainder term `htr` and the defect term `hdef` of `Limit.ptwise_density_bound` are
still hypotheses; only the reaction half of
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column` is discharged here. Both remaining terms
now have their blocking ingredient available (`SchurTest.tsum_TKbarE_sq_le` plus the two pointwise
column masses), so what is left for them is assembly of the same kind as this module, not a new
estimate.
