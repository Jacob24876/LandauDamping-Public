---
module_path: LandauDamping/Limit/Smoothing/Term.lean
import_path: LandauDamping.Limit.Smoothing.Term
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p18
  - gaussian-symbol
  - velocity-moments
  - smoothing
---

# `LandauDamping/Limit/Smoothing/Term.lean`

P18 Layer B, part 1: **one summand** of the moment Leibniz expansion of `S_eps`, named and priced.
`Limit.sepsMoment` is the landed velocity-moment family of `S_eps b_0`,

```
sepsMoment eps b alpha = sum_{gamma <= alpha} C(alpha,gamma) (-i)^{|gamma|} (d_eta^gamma sigma_eps) b_{alpha-gamma},
```

and every estimate of this packet is a `Finset.Iic` triangle inequality over its summands.
`Limit/Smoothing/MomentSum.lean` does the sums.

**The mathematics is `lem:P08-vSeps-norm`** (`Gevrey/Nonlinear/VelocityNorm.lean`), the *same*
estimate on the `l^2_k L^2_eta` carrier at the Gevrey weight, with the same `Gamma_m` collapse. It
is not reusable verbatim -- different carrier, `mixedL2` versus `sobolevNormQ` -- but these scripts
are read off it rather than invented, and it should be cited, not re-derived. No declaration here
carries a source label of its own; every one is a helper.

## Main definitions

- `sepsMomentTerm` — the `gamma`-th summand as a coefficient field,
  `C(alpha,gamma) (-i)^{|gamma|} (d_eta^gamma sigma_eps) c`. Named so that the three prices and the
  triangle inequality talk about one object rather than an inline expression repeated six times.

## Main theorems

- `sepsMoment_eq_finsetSum_term` — `Limit.sepsMoment` **is** the `Finset.Iic` sum of its named
  summands, definitionally; the bridge every statement downstream crosses exactly once.
- `sepsMomentTerm_zero` — at `gamma = 0` the summand is `S_eps c` itself. This is the summand with
  no derivative taken, hence no bracket to spend, hence the one Layer A must pay for. The index
  `fun _ => 0` of the landed `Nonlinear.sepsDerivSymbol_zero` is `(0 : Fin d -> N)` only up to
  unfolding `Pi.instZero`, the same defeq step `Limit.sepsMoment_zero` takes.
- `measurable_sepsMomentTerm_symbol` — the uncurried multiplier is measurable on `coeffMeasure d d`:
  the lattice factor is countable and discrete, and the frozen-`k` fibre is `C^infty` in `eta`.
- `aestronglyMeasurable_sepsMomentTerm`, `aestronglyMeasurable_sepsMoment` — the
  `coeffMeasure`-level forms, for the summand and for the whole sum.
- `aestronglyMeasurable_sepsMomentTerm_fibre`, `aestronglyMeasurable_sepsMoment_fibre` — the
  **fibrewise** forms. Both are needed and neither subsumes the other: no
  product-to-fibre bridge for `coeffMeasure = count (x) volume` exists in either repository, and
  `Limit.dtMoment`'s and `Limit.shearDot`'s measurability lemmas consume the fibrewise shape while
  `Limit.sobolevNormQ_finsetSum_le` consumes the product shape.
- `sobolevNormQ_sepsMomentTerm_le` — the **multiplier** price, `C(alpha,gamma) Sigma^{(|gamma|)}`
  with no order change, off `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one` and
  `||(-i)^{|gamma|}|| = 1`. **`eps`-free.**
- `sobolevNormQ_sepsMomentTerm_le_gain` — the **bracket-gain** price: the same constant while
  *gaining* `|gamma|` Sobolev orders, off
  `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le`. **Also `eps`-free**, and this is what
  makes every `gamma != 0` summand of the order-gain form free. At `gamma = 0` it degenerates to
  the multiplier price and gains nothing, which is exactly why Layer A exists.
- `multiChoose_mul_SigmaConst_le_GammaConst` — `Gamma_m` dominates a SINGLE summand's constant, not
  only the whole bracket. The termwise form is what a case split on `gamma = 0` needs;
  `Nonlinear.sum_multiChoose_mul_SigmaConst_le_GammaConst` is the sum form.

## Mathematical role

The three prices of one summand, and the measurability that lets them be summed. All three are
needed: the multiplier price for the honest per-index Leibniz bound, the bracket-gain price for the
`gamma != 0` summands of the order-gain form, and Layer A's Gaussian price for `gamma = 0`.

## Downstream users

`Limit/Smoothing/MomentSum.lean`, `Limit/Smoothing.lean`, `Limit/ClosureTable.lean`.

## Compatibility notes

- `Limit.aestronglyMeasurable_coeffFinsetSum` and `Limit.weightedCoeffSq_coeffFinsetSum_ne_top`
  (`Limit/CauchyRepair/VectorProduct.lean`) **lost their `private`** in this packet so that this
  module could use them; the alternative was a second copy of the same two-line induction, which is
  the duplication `run_acceleration.md` section 1.3 records. Both carry a note saying so.
- `alpha - gamma` is truncated `N` subtraction on `Fin d -> N`. Inside `Finset.Iic alpha` the order
  is pointwise, so it is the honest difference; nothing here quantifies over all `gamma`.

## Deferred tasks

None.
