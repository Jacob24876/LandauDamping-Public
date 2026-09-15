---
module_path: LandauDamping/Limit/CauchyRepair/Symbol.lean
import_path: LandauDamping.Limit.CauchyRepair.Symbol
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
alignment:
  - label: eq:P15a-commutator-bound
    declaration: abs_jbr_rpow_sub_le
    status: partial
    divergence: "Proved only for `q >= 1` rather than the source's `q >= 0`. That is the range the
      source itself uses and says it uses (`q_0 > d >= 1`), so no consumer is affected."
  - label: eq:P15a-two-pieces
    declaration: abs_mixedBracket_rpow_sub_shear_le
    status: proved
  - label: eq:P15a-commutator-bound
    declaration: norm_dtSymbol_le
    status: partial
    divergence: "The source's `|p(xi)| <= <xi>` omits the `t`-dependence of the streaming symbol
      `i(eta - tk)`: on this carrier `|eta - tk| <= (1 + |t|) <k,eta>` and no `t`-free bound holds,
      so with `Phi` and `w` fixed the left side of `eq:P15a-commutator-bound` grows linearly in `t`
      while its right side does not. The Lean bound therefore carries the factor `1 + |t|` the
      source drops. Blueprint finding M1; harmless downstream, since
      `prop:P15a-cauchy-repaired` already allows its constant to depend on `T` and carries `(1+T)`
      factors. Register entry `MATH-P15a-commutator-modesum`."
  - label: eq:P15a-two-pieces
    declaration: mixedBracket_rpow_sub_one_shear_le
    status: proved
tags:
  - landau-damping
  - p15a
  - mean-value
  - japanese-bracket
---

# `LandauDamping/Limit/CauchyRepair/Symbol.lean`

P15a Layer C: the mean-value and Peetre symbol bounds behind `lem:P15a-commutator` — the estimates
that turn the commutator `[<grad>^q, Phi .]` into one gained derivative.

## Main theorems

- `rpow_add_le_two_rpow_mul` — the `rpow` "Peetre by doubling" inequality
  `(a+b)^p <= 2^p (a^p + b^p)` for `0 <= p`, `0 <= a`, `0 <= b`. Confirmed absent from
  `AnalysisBase` by the blueprint's reuse survey.
- `mixedBracket_onLine_le_sqrt_two_latticeBracket` — the on-line-vs-lattice conversion
  `<l, t.l> <= sqrt 2 . <t> . <l>`, **unconditional in `l`**, unlike the landed
  `CylinderFourier.mixedBracket_onLine_le_sqrt_two_mul`, which needs `l != 0` and produces
  `latticeNorm l`. This is where every `(1+t)` power in the packet comes from, and the blueprint
  requires the conversion be done once, here, and never repeated.
- `abs_jbr_rpow_sub_le` — the mean-value bound
  `||<Y+Z>^q - <Y>^q| <= q 2^{q-1} ||Z|| (<Y+Z>^{q-1} + <Y>^{q-1})`, by FTC along the affine
  segment. The sharp step is that `Y + theta.Z` is a **convex combination** of `Y` and `Y+Z` for
  `theta in [0,1]`, so `<Y + theta.Z> <= max <Y> <Y+Z>`.
- `abs_mixedBracket_rpow_sub_shear_le` — the same bound at the shear geometry, via `mixedEmbed`.
- `norm_dtSymbol_le` — `||D_t`'s symbol`|| <= (1 + |t|) <k,eta>`. See the divergence row: the `t`
  factor is blueprint finding M1.
- `mixedBracket_rpow_sub_one_shear_le` — the second split, the one the tex's own boldface warns
  must be done **before** convolving.

## Mathematical role

`lem:P15a-commutator`'s proof needs three ingredients and this file supplies all three: the
mean-value bound on the weight difference, the bound on the streaming symbol, and the Peetre split
of the residual bracket. Composed with the landed sheared-`ℓ^1` Minkowski bound
(`Nonlinear.memLp_summable_and_mixedL2_le_of_enorm_le_shearConv`) they give
`eq:P15a-commutator-bound`.

## Downstream users

`Limit/CauchyRepair/Commutator.lean` — blueprint items 25–27 (`commCoeff_sobolevNormQ_le`,
`xlowNorm_commCoeff_le`, `commCoeff_bound_at_background`), **landed**. All three ingredients of this
file are consumed there: `abs_mixedBracket_rpow_sub_shear_le` and `norm_dtSymbol_le` inside
`mixedBracket_mul_abs_rpow_sub_le`, `mixedBracket_rpow_sub_one_shear_le` at `q := q_0 + 1` in the
same place and again in `Product.lean`'s Peetre split, and
`mixedBracket_onLine_le_sqrt_two_latticeBracket` in the triangle-inequality branch.
`Limit/CauchyRepair/Product.lean` (item 23) is the second consumer.

## Compatibility notes

- **This file deliberately does not depend on `Gevrey/Commutator/Core.lean`.** That module's
  `abs_symbolBE_sub_le` requires `0 < s < 1` — so never the pure Sobolev weight — and carries the
  paraproduct support restriction `<Z> <= (1/8)<Y>`, which the tex's global mean-value bound
  deliberately avoids. The segment substrate (`jbr_segment_hasDerivAt`,
  `abs_jbr_segment_deriv_le`) *is* reused, from `Gevrey/Commutator/Symbol.lean`.
- **This file is not a Kato–Ponce or fractional-Leibniz estimate**, and none is needed anywhere in
  the packet. `rem:P15a-not-KP`'s operative content ("do not state a general Kato–Ponce lemma in
  `AnalysisBase`") is honoured: every bound here is a mean-value bound on one explicit weight.
  The Kato–Ponce clause of register entry `MATH-P15-cauchy-derivloss` should be **withdrawn**
  rather than left unfired.
- All exponents are `Real.rpow`.

## Deferred tasks

None. Every declaration is unconditional in its stated regime.
