---
module_path: LandauDamping/Limit/GlobalData/PtwiseBackground.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseBackground
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - density
  - pointwise-estimate
  - volterra
  - resolvent
  - constants
  - r6r7
---

# The causal-convolution Cauchy-Schwarz and the linear/background term (BMM `ineq:rhoPtBackground`, item 3)

## Main definitions

- `KbgPt` — `4 C_0^2 / gamma`, the resolvent majorant kernel's uniform `L^2(0,infinity)` mass.

## Main theorems

- `Nb_sq_eq_tsum` — `def:P10-Nb`'s square root undone: `N_b[u](T)^2` is the punctured-lattice sum
  of its per-mode squares.
- `ofReal_wAbs_sq_le_of_causal_major` — the per-mode Cauchy-Schwarz step for an ARBITRARY causal
  majorant: a weighted modulus dominated by `int_{(0,t]} m(tau) (<tau>^b A norm(v(tau,k))) dtau`
  with `norm(m)^2_{L^2(0,t]} <= M_2` obeys `(<t>^b A norm(u(t,k)))^2 <= M_2 N_b^2[v](T)|_k`.
- `KbgPt_nonneg` — that constant's positivity lemma.
- `lintegral_ofReal_resKernelMaj_sq_le` — the resolvent kernel's `L^2` mass on the causal window,
  `4 C_0^2 / (gamma norm(k)^3) <= K^pt_bg`, in closed form.
- `rhoPtSq_resConv_le` — the linear/background term at a fixed time:
  `rhoPtSq P (R*H) t <= K^pt_bg N_b[H](T)^2` for `t` in `(0,T]`, with **no** `<t>` loss.

## Mathematical role

Layer 3 of the R11 split of `Limit/GlobalData/PtwiseDensity.lean`. `R*H` is the resolvent form of
BMM's homogeneous-background Duhamel term
`int_0^t rho-hat_k(tau) norm(k)^2 W-hat(k) (t-tau) f-hat^0(k(t-tau)) dtau`, the conversion being
`Volterra.Resolvent.volterra_solve` (`prop:P10-volterra`). The proof is the source's own:
`lem:P10-kernel-major` (`Volterra.Resolvent.wAbsTrunc_resConv_le`) turns the weighted resolvent
operator into a causal convolution against a kernel of `t - tau` alone, and then Cauchy-Schwarz in
`tau` runs against the `L^2`-in-time bound `ctrl:Mid`. The kernel's `L^2(0,infinity)` mass is
`4 C_0^2 / (gamma norm(k)^3)`, computed here in closed form from
`m_k(u)^2 = (C_0/norm(k))^2 exp(-(gamma/4) norm(k) u)`; the landed
`Volterra.Resolvent.Cres = 8 C_0 / gamma` is the same kernel's `L^1` mass.

`ofReal_wAbs_sq_le_of_causal_major` is deliberately stated for an arbitrary majorant `m`, because
the argument is used three times in the Stage-A cluster: here with
`Volterra.Resolvent.resKernelMaj`, and in `Limit.rhoPtSq_Hdef_le` (`PtwiseDefect.lean`) with
`Density.defKernelMaj`, whose causal shape comes from `Density.weighted_kernel_le`.

`Nb_sq_eq_tsum` is a companion of `Volterra.Resolvent.Nb` and would sit as naturally in
`Volterra/Resolvent/Functional.lean`; it is kept in the Stage-A cluster so that the packet touches
no landed file.

## Interval and regime

`t` in `(0,T]` throughout. `lintegral_ofReal_resKernelMaj_sq_le` needs `0 <= C_R`, `0 < gamma` and
a nonzero mode (the exact mass carries a `norm(k)^{-3}`, spent on `norm(k) >= 1`);
`rhoPtSq_resConv_le` needs in addition a resolvent obeying `ass:P10-resolvent`
(`Volterra.Resolvent.ResDecay`). **No `<t>` loss anywhere in this module.**

## Source correspondence

BMM, *Landau damping: paraproducts and Gevrey regularity*, arXiv:1311.2870,
`ineq:rhoPtBackground` (`:1822-1831`), the Cauchy-Schwarz step being `:1826-1829`. The Lean
statement is for the RESOLVENT convolution `R*H` — the solved form of the source's
homogeneous-background Duhamel term — and is bounded by `N_b[H]`, not `N_b[rho]`, with the
explicit constant `4 C_0^2 / gamma` rather than the source's `K_3`. The full source table, and
the reason it is recorded as prose rather than as an `alignment:` block
(`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`), live on
`landaudamping_limit_globaldata_ptwisedensity.md`.

## Downstream users

`Limit.ptwise_density_bound` (`PtwiseDensity.lean`) consumes `rhoPtSq_resConv_le`, `KbgPt` and
`KbgPt_nonneg`; `Limit.rhoPtSq_Hdef_le` (`PtwiseDefect.lean`) consumes
`ofReal_wAbs_sq_le_of_causal_major`.

## Compatibility notes

Pure relocation from `PtwiseDensity.lean` at R11: no declaration renamed, no statement changed,
no proof step altered. `LandauDamping/All.lean` imports this module explicitly, and every former
importer of `PtwiseDensity` still sees these six declarations through that module's imports.

`rhoPtSq_resConv_le`'s `hHfin` binder reads `forall k, k /= 0 -> NbSqMode P T H k /= top`; it was
widened to that shape (from every mode) at the R6/R7 wiring, before this relocation. The proof
uses it only at nonzero modes, since `rhoPtSq` and `Volterra.Resolvent.Nb` are punctured-lattice
quantities.
