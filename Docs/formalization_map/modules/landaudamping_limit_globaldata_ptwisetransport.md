---
module_path: LandauDamping/Limit/GlobalData/PtwiseTransport.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseTransport
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - density
  - pointwise-estimate
  - schur-test
  - landau-damping
  - r6r7
---

# The transport/remainder term, pointwise in time (`thm:P11-easy` at a fixed time)

## Main theorems

The first two names below are declared in the `LandauDamping.Density` namespace, the rest in
`LandauDamping.Limit`.

- `colBoundPtE_timeKernel1`, `colBoundPtE_tk2base` — the two `k`-diagonal time
  kernels' pointwise-in-time column masses: `N1 <= 5^(b/2)` and `N2 <= Cgap`, both constant in
  `(t,tau)`.
- `rhoPtSq_Tnl_le` — `thm:P11-easy` at a fixed time:
  `norm(A T_nl(t))^2 <= K * (N_b[rho](T) * Ener_eps(T))^2` for `t in (0,T]`.
- `htr_of_bounds` — its conclusion in `Limit.ptwise_density_bound`'s own `htr` shape.

## Mathematical role

`Density.Nb_easy_le` (`thm:P11-easy`) is the `L^2`-in-time transport estimate
`N_b[T_nl](T) <= C_nl * N_b[rho](T) * Ener_eps(T)`. BMM's pointwise density bound needs the same
at one fixed time (its items `ineq:rhoPtTrans` and `ineq:rhoPtRemainder`, which this repository's
single `T_nl` covers together).

**No `<t>` loss here either.** `thm:P11-easy`'s two Schur factors are `k`-DIAGONAL scalar time
kernels (`SchurTest.diagKernel`; the mode is a spectator). For a diagonal kernel the
pointwise-in-time column mass collapses to the kernel value itself
(`SchurTest.colSumPt_diagKernel`), so the second Schur factor is the plain sup `sup_tau N(t,tau)`
— and both kernels are bounded by a constant uniformly in `(t,tau)`, since each carries
`<tau>^{-nu}` with `nu > 1` (and `N2` also `<t>^{-2} <= 1`). Only the reaction kernel, which is
not diagonal and carries a `t - tau` factor, pays BMM's `<t>`.

Everything else in `thm:P11-easy`'s proof is reused unchanged: the pointwise-in-`(t,k)` majorant
`Density.ofReal_wAbs_Tnl_le`, the two `w`-integrals `Density.lintegral_wblock_le` and
`Density.lintegral_wblock_mul_jbr_le`, and the density norm
`Density.rpow_lintegral_easyDensity_le` fed by `Density.Phiflat_le_Ener`. Only the Schur step
changes: `SchurTest.tsum_diagKernel_sq_le` at the fixed `t` in place of
`SchurTest.lintegral_diagKernel_sq_le`. As in `Limit.rhoPtSq_THL_le`, the `ell^2_k` triangle
inequality is replaced by `Limit.enn_add_sq_le`'s cruder `(a+b)^2 <= 4(a^2+b^2)`, the `4` being
absorbed into the existential constant.

## Source correspondence (prose, not an `alignment:` block)

| BMM label | line | Lean declaration | how the Lean statement differs |
| --- | --- | --- | --- |
| `ineq:rhoPtTrans` | 1879 | `Limit.rhoPtSq_Tnl_le` | stated for this repository's single `Density.THL`-complement `T_nl`, which covers the source's transport and remainder terms together; squared rather than a norm; existential constant in place of `C_nl`'s closed form |
| `ineq:rhoPtRemainder` | 1908 | `Limit.rhoPtSq_Tnl_le` | same declaration, same divergences |

BMM rows are recorded as prose for the reason given on
`Docs/formalization_map/modules/landaudamping_limit_globaldata_ptwisedensity.md`
(`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`).

## Downstream users

`Limit.ptwise_density_bound`'s `htr` hypothesis, which `Limit.htr_of_bounds` now discharges from
landed material.

## Compatibility notes

`Density.Nb_easy_le` is untouched. One hypothesis differs from it: `0 <= C_W` is ASSUMED here
rather than derived, because the existential constant `K` is chosen before the data `W` is
introduced and `Density.zero_le_C_W` needs `W`. That costs nothing at any call site —
`Density.zero_le_C_W P W hW` supplies it from the same `hW` this theorem already takes.

The constant is existential, where `Nb_easy_le`'s is the named `Density.Cnl`. Writing the closed
form would mean naming a `CnlPt` carrying two square roots and the crude `4`; the repo-wide
convention (`AGENTS` "constants uniform-by-type") is that what matters is the quantifier order,
which is the same here: `K` depends on `(d, P, C_W)` alone.

## Deferred tasks

None for this term.
