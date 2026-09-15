---
module_path: LandauDamping/Limit/ClosureTable/FieldFactor.lean
import_path: LandauDamping.Limit.ClosureTable.FieldFactor
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p18
  - closure-table
  - regularized-field
  - constants
---

# `LandauDamping/Limit/ClosureTable/FieldFactor.lean`

P18 Layer D, part 1: the three constants of `Limit/ClosureTable.lean`'s closure statements, and the
one estimate all of them share — the **regularized** field's two mode sums, expressed in
`||b||_{X_low(q)}`.

No declaration here carries a source label of its own; every one is assembly, and the labels belong
to the landed factors it composes.

## Why the field factor is landed here rather than inlined

`Limit.bareField_modeSums` bounds the mode sums of the **bare** field of a family. The field of
`eq:reg-profile` is the **regularized** one — and `Limit.fieldCoeff_eq_bareFieldCoeff` is `rfl`, so
the regularized field *is* the bare field of the regularized family `a -> J_eps b_a`. That `rfl` is
the single most useful fact in this layer: every bare-field estimate applies verbatim, at the cost of
one factor `CJlow d q` from `Limit.xlowNorm_Jeps_le` to get back to `b` itself. Both closure items
call it, so it is proved once.

## Main definitions

- `bgConst` — the background term's constant,
  `2^q C_field C_Jlow (#a d (1+floor m))`. Depends on `(d, floor m, q, C_W, gamma_W)` and on
  nothing else — **not** on `eps`, not on `t`.
- `quadConst` — the quadratic term's constant: `bgConst`'s factors times the outer `S_eps`'s
  `N_m Gamma` and the inner `D_t S_eps`'s `N_m (#a d (1+floor m)) (C_1(eps) + Gamma)`. **The only
  constant in Layer D that depends on `eps`**, through `Limit.sepsGainConst 1 eps = O(1/eps)`, and
  for one reason: the inner `D_t S_eps`.
- `rhsConst` — the sum of the two.

## Main theorems

- `bgConst_nonneg`, `quadConst_nonneg` — positivity, each off the landed positivity of its factors
  (`peetreConst_nonneg`, `uniqFieldConst_nonneg`, `CJlow_nonneg`, `uniqMomentCount_nonneg`,
  `Nonlinear.GammaConst_pos`, `Limit.sepsGainConst_nonneg`).
- `field_factor_le` — the pure-arithmetic step behind both closure items: the two mode-sum bounds
  recombine into `(1+t)^q C_field C_Jlow ||b||`, because `(sqrt 2 <t>)^q <= (sqrt 2)^q (1+t)^q`
  (`Limit.sqrt_two_jbr_rpow_le`) and `(1+t)^q >= 1`. Stated over plain reals so that the inequality
  is visible and `linarith`-checkable rather than buried in a five-factor `nlinarith`.
- `regField_modeSums_le` — the regularized field's `l^1_k` and weighted-`l^2_k` mode sums, both
  bounded by a constant times `||b||_{X_low(q)}`. `Limit.bareField_modeSums` at the family
  `a -> J_eps b_a` composed with `Limit.xlowNorm_Jeps_le`. This is the one place the `Jeps`-side
  hypotheses (velocity-moment naming, `S3RegX`, fibre `L^2` integrability, order-`q` finiteness) are
  consumed.

## Mathematical role

The field half of the closure table. Everything about `W`, about the regularizer `J_eps`, and about
the step from the regularized family back to `b` is confined to `regField_modeSums_le`; the two
closure items see only its two conclusions.

## Downstream users

`Limit/ClosureTable.lean`.

## Compatibility notes

- `eps <= 1` is required (via `Limit.xlowNorm_Jeps_le` at `eps_1 = 1`), where Layers A-C need only
  `0 < eps`. That is the regularizer's constraint, not the smoothing bound's.
- The `Jeps`-side hypotheses are stated about `fun a => Jeps eps (b a)` rather than about `b`,
  deliberately: that is the family the landed bare-field estimates apply to under the `rfl` above.

## Deferred tasks

None of its own. See `MATH-P18-shearsummable-reg` and `MATH-P18-xlow-cardinality`, which are about
`Limit/ClosureTable.lean` and `Limit/Smoothing/MomentSum.lean` respectively.
