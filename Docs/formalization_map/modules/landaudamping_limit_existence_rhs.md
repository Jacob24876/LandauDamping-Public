---
module_path: LandauDamping/Limit/Existence/Rhs.lean
import_path: LandauDamping.Limit.Existence.Rhs
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-equilibrium
    declaration: envBound_equilibrium_zero
    status: partial
    divergence: "The label is an `L^2`-based Gevrey moment condition on `f^0`; what is proved is a
      POINTWISE weighted sup bound on the equilibrium's zeroth velocity fibre at every order,
      derived from `Limit.EquilibriumClass.hG0bd` (which is P13 H9, not this label) plus spatial
      homogeneity. Recorded against `eq:P00-equilibrium` because that is the source's own statement
      of `f^0`'s Gevrey localization; the Lean hypothesis is `EquilibriumClass`, which is the
      repository's transcription of it."
  - label: eq:P00-lipschitz
    declaration: envBound_regProfileRhsZero_sub
    status: partial
    divergence: "The assembled Lipschitz estimate in the pointwise envelope on the coefficient
      carrier, not in `X_*`, and at the multi-index `alpha = 0`. Same shape as the label: the
      constant is `L = C^{(1)} + C^{(2)}(S + S')`, i.e. a bound on a ball."
  - label: eq:reg-profile
    declaration: envBound_regProfileRhsZero
    status: partial
    divergence: "A ball estimate for the equation's whole `alpha = 0` right-hand side in the
      pointwise envelope; the label is the equation itself, not a bound. The constant is quadratic
      in the datum's envelope, which is the pointwise counterpart of
      `Limit.xlowNorm_regProfileRhs_le`'s quadratic right-hand side."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - envelope
---

# `LandauDamping/Limit/Existence/Rhs.lean`

P20 Layers C and D: **the envelope closure statement for the whole `alpha = 0` vector field** — the
assembled ball estimate and the assembled Lipschitz constant.

## The equilibrium's envelope is free from `EquilibriumClass`

Blueprint risk **R1** flags `henv` for the background term as the least certain field, because
`Limit.EquilibriumClass.hG0bd` bounds the velocity fibre `f^0hat` and its gradient, not the moment
family `f^0_alpha`. At `alpha = 0` — all the `alpha = 0` equation needs — the two coincide
(`hf0hat`), the family is supported on the zero mode (`hf0hom`), and `hG0bd`'s **Gevrey** weight
`e^{lam1 <zeta>^{sstar}}` dominates every polynomial. So R1's pre-approved fallback (a separate
class field for the equilibrium's envelope) is **not** taken.

## Main definitions

- `rhsEnvConst` — the ball constant `C_rhs`, background plus quadratic term. **Quadratic in the
  datum's envelope**, which is why the local existence time depends on the ball radius.
- `rhsLipEnvConst` — the Lipschitz constant `L`, three summands: the linear background term and the
  two legs of the quadratic term's bilinear telescope.

## Main theorems

`rpow_mul_exp_neg_rpow_le` — `u^p e^{-lam u^s} <= ((p/s)/lam)^{p/s} e^{-p/s}`, from
`Analysis.rpow_mul_exp_neg_le` by the substitution `v = u^s` — was promoted (2026-08-28, register
entry `PROM-P20-gaussian-gevrey`) to `AnalysisBase/Analysis/PolyExpSharp.lean` as
`Analysis.rpow_mul_exp_neg_rpow_le`, unchanged. It carried no Landau-damping content; this module
now imports it rather than defining it.

- `mixedBracket_zero_mode` — `<0, eta> = <eta>`.
- `envBound_equilibrium_zero` — the equilibrium's zeroth velocity fibre has a pointwise envelope at
  **every** order, from `EquilibriumClass` alone.
- `envBound_gradVCoeff_zero` — `(grad_v f^0)_0` spends exactly one order.
- `rhsEnvConst_nonneg`, `rhsLipEnvConst_nonneg`, `rhsEnvConst_le_of_le`, `rhsLipEnvConst_le_of_le`
  — positivity and horizon monotonicity of both constants. The
  monotonicity is what makes `Limit.PicardSetup` satisfiable.
- `envBound_regProfileRhsZero` — **the ball estimate**: the whole `alpha = 0` right-hand side is
  envelope-closed.
- `envBound_regProfileRhsZero_sub` — **the Lipschitz estimate**, the contraction's engine.

## Mathematical role

The `X_low` analogue is `Limit.xlowNorm_regProfileRhs_le`, which this module does **not** use: that
theorem's `hJvel`/`hJreg`/`hJL2`/`hJfin` slots are undischargeable with what is landed (see
`MATH-P20-envelope-not-xlow`). The two estimates here are the same two facts in a different norm.

## Downstream users

`Limit/Existence/Picard.lean` (class preservation), `Limit/Existence/Local.lean` (the telescope).

## Compatibility notes

- `0 < P.lam1` comes from `0 < lam2 < lamInf < lam1` and `0 < P.sstar` from `1/3 < s < sstar`, both
  fields of `LDParameters`; neither is assumed here.
- Both constants are stated at a horizon `T` and consumed at `|t| <= T`, so a single constant serves
  on the two-sided interval.

## Deferred tasks

`MATH-P20-envelope-not-xlow`. (`rpow_mul_exp_neg_rpow_le`'s own promotion, tracked on
`PROM-P20-gaussian-gevrey`, landed 2026-08-28 — see "Main theorems" above; that entry stays open
on a larger, unrelated item, the `GevreyScalarInequalities` layer promotion.)
