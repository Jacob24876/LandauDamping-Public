---
module_path: LandauDamping/Limit/Existence/Budget.lean
import_path: LandauDamping.Limit.Existence.Budget
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - envelope
  - moment-hierarchy
  - constants
---

# `LandauDamping/Limit/Existence/Budget.lean`

P20b **Layer I3, part 1** — collapsing the multi-index budget to a budget in the total order.
Blueprint items 13–15. The per-order constant of `MomentRhs.lean` is bounded by

    Top . Shat(|beta|) + Low(|beta|) . Shat(|beta| - 1) ,

with **`Top` independent of the order**. That order-independence is the whole content of blueprint
§0.3/§0.4's "one horizon serves every order": the recursion of `BudgetRec.lean` can absorb any
`Low(n)`, however fast it grows, but a smallness condition `r . Top(n) <= 1/2` holding at every `n`
for one `r` requires `Top` to be constant.

## Main definitions

- `dtTopConst` — the streaming coefficient `(1+T) . eps^{-1} + <T>`. **Absolute** role in `T`
  (blueprint §2).
- `dtLowConst` — item 14's collected lower-order coefficient for the `D_t S_eps` moment envelope.
- `quadLowConst` — the quadratic term's collected lower-order coefficient: `dtLowConst` from the
  outer Leibniz sum's `gamma = 0` term, plus `Gamma_n` times item 14 read one order lower.
- `rhsMomentTop` — **item 15**, the coefficient of `Shat(n)`, and it **does not depend on `n`**. The
  extra factor `<T>` against the landed order-`0` constant `Limit.rhsEnvConst` is the price of
  `Limit.abs_dtSymbol_mul_abs_sepsDerivSymbol_le`'s `gamma != 0` branch (`eq:P08-symbol-pays`),
  invisible at order zero — blueprint §0.4, and it is what makes `htop` a genuinely new smallness
  condition.
- `rhsMomentLow` — item 15's collected coefficient of `Shat(n - 1)`. Grows with `n`; the recursion
  absorbs that growth.

## Main theorems

- `le_gammaConst`, `gammaConst_mono` — the two facts about the Leibniz collapse constant
  `Nonlinear.GammaConst` that the collapse needs: it dominates the whole coefficient sum at every
  index of degree at most `m`, and it is nondecreasing in `m` (read at `|beta|` and at `|beta| - 1`).
- `sepsMomentEnv_mono` — the Leibniz sum is monotone in the budget.
- `sepsMomentEnv_le_of_order` — **item 13, the triangular collapse.** The `gamma = 0` term has
  coefficient exactly `1` (`Nonlinear.multiChoose_self_zero`, `GaussianSymbol.SigmaConst_zero`) and
  budget index exactly `|beta|`; every other term has `|gamma| >= 1`, so its budget index is at most
  `|beta| - 1`. **The coefficient of the top order is `1`, not `Gamma`** — that is what the recursion
  needs. The truncated-`ℕ`-subtraction step is honest only inside `Finset.Iic beta`, which is where
  it is taken (`Limit.sum_sub_add_sum_of_le`).
- `sepsMomentEnv_le_gamma`, `sepsMomentEnv_sub_single_le` — the crude collapse, used for the
  one-step-lower parameter `R` where the index has already descended.
- `dtTopConst_nonneg`, `dtLowConst_nonneg`, `dtLowConst_mono`, `quadLowConst_nonneg`, `rhsMomentTop_nonneg`, `rhsMomentLow_nonneg` — the arithmetic of the constants.
- `dtSepsMomentEnv_le_of_order` — **item 14.** The `D_t S_eps` moment envelope collapsed to the
  total order, at the canonical one-step-lower parameter. Triangular: the top-order coefficient is
  `dtTopConst`, independent of the order.
- `dtTopConst_le_of_le`, `rhsMomentTop_le_of_le`, `quadLowConst_le_of_le`, `rhsMomentLow_le_of_le` —
  monotonicity in the **absolute** horizon. Needed
  only by the base-`0` inhabitation corollary `Limit.exists_picardSetupHi_zero`, which pins the
  absolute horizon equal to the window radius and therefore has to coarsen from `T = 1`; the
  base-point-uniform `Limit.exists_picardSetupHi` evaluates the constants at the ambient `T` and
  needs no monotonicity at all. The two `Low` lemmas were added when `Limit.PicardSetupHi` acquired
  its `hzero` field, which the corollary must discharge at its own pinned horizon.
- `regQuadMomentEnv_le_of_order` — the master collapse: two nested Leibniz sums, item 13 applied
  twice. The top-order coefficient is `Sigma_eps . C_W . M . dtTopConst`, independent of the order.
- `rhsMomentEnvConst_le_of_order` — the collapse of the **whole** per-order constant, and what the
  graded ball estimate consumes. The background term carries no budget at all, so it is absorbed
  against `1 <= Shat(|beta| - 1)`; that is the only place the hypothesis `1 <= Shat 0` is spent, and
  it is what item 25 supplies by taking the ball radius `S_in(0) + 1`.

## Mathematical role

The bridge between a multi-index-indexed Leibniz calculus and a budget the recursion of
`BudgetRec.lean` can define by `Nat.rec`. Blueprint §0.3 records this as the single largest
simplification of the P20b planning pass: because the collapse reads exactly **one** previous value,
no well-founded recursion over `Fin d → ℕ` and no factorial/Gevrey-algebra ansatz is needed.

## Downstream users

`Limit/Existence/BudgetRec.lean`, `Limit/Existence/HiSetup.lean`.

## Compatibility notes

- The time `T` is in its **absolute** role throughout this file; no base time and no elapsed radius
  appears. Those enter only with the recursion.
- ⚠ **Divergence from the blueprint's item text, disclosed.** Item 14's `dtLowConst` is collected as
  `((1+T)eps^{-1} + <T> + n) . Gamma_n` rather than the blueprint's
  `((1+T)eps^{-1} + <T>) . Gamma_n + n . (1 + Gamma_n)`. The two differ only by which crude bound is
  taken for the remainder's integer coefficient; `1 <= Gamma_n`
  (`Nonlinear.one_le_GammaConst`) makes the present form the smaller of the two, and nothing
  downstream needs sharpness. No source label is attached, so no `alignment:` row is involved.
- No `alignment:` rows: every item of this layer carries `label:—` in the blueprint. The constants it
  is built from carry `eq:P08-Gamma` and `eq:P08-symbol-pays`, which are cited by the modules that
  prove them (`Gevrey/Nonlinear/Constants.lean`, `Gevrey/Nonlinear/SymbolPays.lean`), not re-claimed
  here.

## Deferred tasks

None of its own.
