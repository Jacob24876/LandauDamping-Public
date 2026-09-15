---
module_path: LandauDamping/Gevrey/Background/Scalar.lean
import_path: LandauDamping.Gevrey.Background.Scalar
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: lem:P07-moving
    declaration: latticeBracket_le_sqrt_two_mul_latticeNorm
    status: proved
    divergence: the punctured-lattice half of the lemma only; the identity for the bracket on the
      free-transport line and the unpunctured comparison are AnalysisBase's
      `mixedBracket_onLine_sq` and `mixedBracket_onLine_le_latticeBracket_mul`.
  - label: lem:P07-moving
    declaration: mixedBracket_onLine_le_sqrt_two_mul_latticeNorm_mul_jbr
    status: proved
    divergence: display `eq:P07-moving-k` only, and it is proved for every real `t` where the
      source states nonnegative `t`, since positivity of `t` is not consumed.
  - label: lem:P07-exp-poly
    declaration: expPolyConst
    status: proved
    divergence: the closed-form constant of `eq:P07-exp-poly`, transcribed verbatim, positive part
      included; this is the blueprint's gate G5-a rather than an existential constant.
  - label: lem:P07-exp-poly
    declaration: rpow_add_natLog_le_rpow_add_expPolyConst
    status: proved
    divergence: display `eq:P07-exp-poly` itself, on the source's range `R >= 1`, with the constant
      bound outside the universal quantifier over `R`.
  - label: lem:P07-exp-poly
    declaration: gevrey_rpow_mul_le_exp
    status: proved
    divergence: the closing "Consequently" clause of the lemma, with the constant bound outside the
      quantifier over the frequency, per the uniform-by-type rule.
tags:
  - landau-damping
  - gevrey
  - japanese-bracket
  - exp-beats-poly
  - young-inequality
  - asymptotics
  - d1-promotion-candidate
---

# P07 slice 1 -- the scalar gap-fillers

Four scalar inequalities P07 uses that neither this repo nor `AnalysisBase` carried: the
punctured-lattice half of `lem:P07-moving`, and `lem:P07-exp-poly` ("exponential beats polynomial,
with an explicit constant") together with its Gevrey corollary.

## Main definitions

- `expPolyConst` -- the constant of `eq:P07-exp-poly`, verbatim, with the positive part spelled `max 0`. At `N = 0` the bracketed term is `0` automatically, since Mathlib's `Real.log 0 = 0`; that is the source's own parenthetical.

## Main theorems

- `latticeBracket_le_sqrt_two_mul_latticeNorm` -- the punctured comparison for `k` nonzero. **False at `k = 0`**, where the left side is `1` and the right side `0`.
- `mixedBracket_onLine_le_sqrt_two_mul_latticeNorm_mul_jbr` -- `eq:P07-moving-k`, for `k` nonzero and every real `t`.
- `expPolyConst_nonneg` -- nonnegativity of the constant, for `0 < p <= q`, nonnegative `A`, positive `mu`.
- `rpow_le_half_mul_rpow_add_youngConst` -- half (i), the power term, for **every** nonnegative `R`, by weighted arithmetic-geometric mean at weights `(p/q, 1 - p/q)`.
- `natLog_le_half_mul_rpow_add_logConst` -- half (ii), the logarithmic term, on `R >= 1`, from `log y <= y - 1`.
- `rpow_add_natLog_le_rpow_add_expPolyConst` -- **`eq:P07-exp-poly`** itself, the tex's own split of `mu` into two halves.
- `gevrey_rpow_mul_le_exp` -- the "Consequently" clause: for `0 < s < s' <= 1` there is a single positive constant, chosen before the frequency, dominating the Gevrey factor times a polynomial by the larger Gevrey factor.

## Mathematical role

`rpow_add_natLog_le_rpow_add_expPolyConst` is what makes `lem:P07-sufficient` possible -- the
checkable sufficient condition for `ass:P07-f0`(F0b), hence the non-vacuity witness for finiteness
of `Theta^0`. The two bracket lemmas feed `lem:P07-field-density`, which is where the single power
of the time bracket in `C_star` is created.

## Downstream users

`Gevrey/Background/Multipliers.lean` (item 7) and `Gevrey/Background/Equilibrium/Bounds.lean`
(`lem:P07-sufficient`).

## Compatibility notes

The tex proves `eq:P07-exp-poly` by locating two critical points by differentiation. The
formalization takes an equivalent calculus-free route that reproduces **the same closed form**:
weighted AM-GM (`Real.geom_mean_le_arith_mean2_weighted`) evaluated at the tex's own critical
point for the power term, and `Real.log_le_sub_one_of_pos` evaluated at the tex's second critical
point for the logarithmic term. The hypothesis `s' <= 1` is carried in `gevrey_rpow_mul_le_exp`
because the source states it; only `s < s'` is consumed, hence the local
`linter.unusedVariables` suppression, which the docstring explains.

## Deferred tasks

Promotion (register entries `M-batch`, `PROM-P07-base`): **none of this is Landau-damping-specific**.
The blueprint proposes the two bracket lemmas for
`AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket` and the two scalar ones for a new
`AnalysisBase/Analysis/ExpBeatsPoly.lean`. They land here because the cross-repo round trip is a
scheduled batch, not because they belong to the paper layer; the module is written to the promotion
standard and mentions no `LDParameters`, no Gevrey radius and no P0x object. No
`sorry`/`admit`/`axiom`.
