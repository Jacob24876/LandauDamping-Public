---
module_path: LandauDamping/Limit/GlobalData/PtwiseField.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseField
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - field
  - pointwise-estimate
  - gevrey
  - landau-damping
  - r6r7
---

# R7 — the characteristic-line field estimate, from the pointwise density bound

## Main theorems

- `fieldMode_sq_mul_jbr_le` — the per-mode step:
  `<t> * e^{2 lam2 <k,kt>^s} * (|k| |W(k)| |rho(t,k)|)^2 <= C_W^2 * wAbs(t,k)^2`.
- `fieldPtSq_le` — the field endpoint:
  `sum_{k/=0} e^{2 lam2 <k,kt>^s} E(k)^2 <= C_W^2 * K * eps0^2`, uniformly in `t`.

## Mathematical role

`cleanLD.tex`'s field endpoint (`thm:MV`, `:144`) is
`sum_{k/=0} e^{2 lam2 <k,tk>^s} norm(Ehat_F(t,k))^2 <= (C eps)^2`, uniformly in `t >= 0`. This
module derives it from `Limit.ptwise_density_bound`'s conclusion
`norm(A rho-hat(t))^2 <= K <t> eps0^2` in one summation.

**The `lam1 > (3/2) lam2` constraint is gone.** `_formalization/r7_scoping.md` priced this step
against the OLD input `Limit.damping_modewise`, whose exponential rate is `(2/3) lam_inf` — a
cube-root loss inherent to the generic `FunctionSpaces.lipschitz_tail_decay_weighted` mechanism,
not to R7. Summing that against `e^{2 lam2 <.>^s}` needs `lam2 < (2/3) lam_inf`, which forces the
public ratio `lam1 > (3/2) lam2` that `cleanLD.tex` does not state. That constraint was a property
of the retired route. `Limit.rhoPtSq` carries the UNDEGRADED radius `lam(t)` in its symbol
`A(t;k,kt) = e^{lam(t)<k,kt>^s} <k,kt>^sigma`, so the comparison needed here is only
`lam2 < lam(t)`, and `lam2 < lam_inf < lam(t)` is already in `LDParameters` (`hlam2inf`,
`lamInf_lt_lam`). No new hypothesis and no ratio.

**The `<t>` is absorbed, with room to spare.** This is the question the blueprint flagged as
"confirm explicitly, don't assume": `rhoPtSq`'s weight carries `<t>^{2b}` with `b > 6`, so
`lem:Ptwise`'s single `<t>` is paid out of it and `<t>^{1-2b} <= 1`. The conclusion carries no
`t`-dependence at all. Only `1 <= 2b` is used.

The three per-mode ingredients are the symbol bound `|W(k)| <= C_W |k|^{-2}` with `|k| >= 1` (which
gives `|k| |W(k)| <= C_W`), the radius comparison followed by `<k,kt>^sigma >= 1`, and
`<t> <= (<t>^b)^2`.

The field-mode modulus enters as an abstract `E` with the single hypothesis
`E k <= |k| * |W(k)| * |rho(t,k)|`. That is exactly the modulus of
`Limit.bareFieldCoeff W . t k = -i k W(k) rho(t,k)`, so any concrete field with that shape
instantiates it; keeping `E` abstract means the statement is about a field rather than about one
algebraic expression.

## Source correspondence

`cleanLD.tex` `thm:MV` (`:142-153`), field clause. This module supplies the summation step, not
the endpoint itself: the endpoint additionally needs `ptwise_density_bound` instantiated at the
constructed solution, which is the residual recorded in
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`. No `alignment:` row is claimed here for
that reason — the row belongs on whatever declaration eventually states the endpoint.

## Downstream users

R6/R7 Stage B. Nothing consumes it yet.

## Compatibility notes

`Limit.damping_modewise` and `Limit.damping_modewise_uniform_le` are untouched and remain true;
this module simply does not use them, which is the whole point.

Stated for every real `t`, not only `t >= 0`: `lam2 < lam(t)` holds on all of `R` (`antitone_lam`
is not needed) and `<t> >= 1` always, so no positivity hypothesis is required.

## Deferred tasks

R6 (the scattering half of Stage B) is not started. `_formalization/r6_scoping.md` prices it as a
multi-stage packet: it needs a Gevrey-weighted scattering carrier (a genuinely new object — today's
`xscatNorm` is unweighted), the inheritance of the stronger-radius bound by `g_inf`, and a
weak-convergence-plus-uniform-bound interpolation lemma that does not exist in this tree. Tracked
under `_formalization/deferrals.yaml#MATH-MAIN-quantitative-endpoints`.
