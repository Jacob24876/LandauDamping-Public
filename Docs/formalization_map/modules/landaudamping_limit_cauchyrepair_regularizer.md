---
module_path: LandauDamping/Limit/CauchyRepair/Regularizer.lean
import_path: LandauDamping.Limit.CauchyRepair.Regularizer
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: rem:P15a-vbeta-Jeps
    declaration: xlowNorm_Jeps_le
    status: partial
    divergence: "The inequality is the source's -- `||J_eps h||_{X_low} <= C||h||_{X_low}` with an
      explicit `eps`- and `t`-uniform `C >= 1` -- but the constant is `CJlow d q_0 = 2^{q_0/2} .
      max 1 Gamma_*^{(0)}(q_0,0,1)`, not the blueprint's displayed `CJ d P eps1`. `CJ` is the
      *Gevrey* constant `2^{(sigma+1)/2} . max 1 Gamma_*^{(0)}(sigma+1, lambda(0), s)` and is the
      wrong object at the bare Sobolev weight; landing a bare-weight constant is the honest reading
      of GATE-D branch (a) ('states the `X_low` version directly and edits nothing landed'). The
      source cites this bound as already available at order `q_0`, which it was not: the landed
      `enerFun_Jeps_le` is stated at the Gevrey weight only, so this item supplies what the citation
      assumes. `eps1` is retained as an argument for the blueprint's shape and is used only via
      `eps <= eps1 <= 1`."
  - label: rem:P15a-vbeta-Jeps
    declaration: xlowNorm_Seps_le
    status: proved
tags:
  - landau-damping
  - p15a
  - regularizer
  - x-low
---

# `LandauDamping/Limit/CauchyRepair/Regularizer.lean`

P15a's `J_eps` / `S_eps` boundedness at the **bare Sobolev weight** — `lem:P15-reg-bounded`'s route
re-run at `X_low`'s order, which is what `rem:P15a-vbeta-Jeps` assumes exists and which the landed
`Limit/RegularizerBounded.lean` supplies only at the Gevrey weight.

## Main definitions

- `bareHeatKernel` — the bare Young kernel `2^{q_0/2}(Theta_eps(w) <w>^{q_0})`, the analogue of
  `heatGevreyKernel` with the Gevrey exponential dropped.
- `CJlow` — the bare-weight constant `2^{q_0/2} . max 1 Gamma_*^{(0)}(q_0, 0, 1)`. The `max 1`
  makes `one_le_CJlow` unconditional, so the contraction half and the genuinely bounded half can be
  stated at one constant, exactly as `CJ` does.

## Main theorems

- `bareHeatKernel_nonneg`, `continuous_bareHeatKernel`, `integrable_bareHeatKernel`, `integral_bareHeatKernel_le` — the kernel's `L^1` theory, off the landed Gaussian-absorption
  lemmas `integrable_thetaepsHeat_mul_gevrey` and `integral_thetaepsHeat_mul_pow_gevrey_le` at
  `mu := 0`, `p := 1`, `j := 0`. The last bounds the kernel mass by `CJlow d q_0`, uniformly for
  `0 < eps <= 1`.
- `CJlow_def`, `one_le_CJlow`, `CJlow_pos`, `CJlow_nonneg` — the constant's algebra.
- `sobolev_weight_mul_thetaeps_le` — the bare Peetre step
  `<k,eta>^{q_0} Theta_eps(eta-xi) <= bareHeatKernel(eta-xi) <k,xi>^{q_0}`, from
  `CylinderFourier.mixedBracket_peetre` at `k_2 = 0` and `Limit.mixedBracket_zero`.
- `lintegral_sobolev_Jeps_le` — the `k`-fibre bound, Young's inequality in `ℝ≥0∞` once.
- `sobolevNormQ_Jeps_le`, `xlowNorm_Jeps_le` — the `J^flat_eps` halves.
- `sobolevNormQ_Seps_le`, `xlowNorm_Seps_le` — the `S_eps` halves, at constant `1`.

## Mathematical role

`X_low` Grönwall arguments need both regularizers bounded on `X_low`, not on the Gevrey energy.
This module supplies that, and it is the only part of the packet that is a re-run of a landed proof
rather than new mathematics: `enerFun_Jeps_le`'s route
(`enorm_Jeps_le_lintegral` -> Peetre -> `lintegral_conv_sq_le`) uses the weight only through a
Peetre step and a Gaussian moment, and at `lambda = 0` both degenerate favourably.

## Downstream users

Blueprint items 23–24 (the product estimate, `Limit/CauchyRepair/Product.lean`) are **landed**, but
they do not yet call this module: `shearDot_sobolevNormQ_le` and `xlowNorm_shearDot_le` are stated
for an arbitrary coefficient field, so a regularized consumer composes them with
`xlowNorm_Jeps_le`/`xlowNorm_Seps_le` at the call site rather than inside. The composition itself
lands with `prop:P15a-cauchy-repaired`'s first field-inside term, i.e. blueprint Layer H, which
still waits on `MATH-P10-regprofile`. So this module has **no** in-repository consumer yet, by
design — it exists because `rem:P15a-vbeta-Jeps` cites a bound that was not landed at `X_low`'s
order.

## Compatibility notes

- **Nothing landed was edited.** GATE-D branch (a) requires exactly that; `enorm_Jeps_le_lintegral`
  and `lintegral_conv_sq_le` are reused verbatim from `Limit/RegularizerBounded.lean`.
- **No `0 <= t` hypothesis, and that is a genuine strengthening over the Gevrey version.**
  `lam_le_lam_zero` was the Gevrey proof's only consumer of `ht`, and it exists to pin the Gevrey
  radius at its largest forward value; the bare weight has no radius to pin. The landed
  `enerFun_Jeps_le` needs `0 <= t` and says so; these do not.
- `xlowNorm_Seps_le` carries only `hfin` — no `heps`, no `hq0` — because `sepsSymbol_le_one` needs
  neither. That is a narrower hypothesis set than the blueprint's item-22 phrasing ("the same with
  `Seps` and constant `1`"), i.e. stronger rather than weaker.
- The `J^flat_eps` here is the landed **repaired** regularizer `M_{Theta_eps} Pi_eps`
  (`MATH-P11-repair-intake`), not the source's `M_{vartheta_eps} S_eps`. The mode cutoff is a
  genuine contraction, spent for free in `enorm_Jeps_le_lintegral`, so the conclusion is at least
  as strong as the source's at the same constant.

## Deferred tasks

None in this module.
