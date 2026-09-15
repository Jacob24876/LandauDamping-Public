---
module_path: LandauDamping/Limit/CauchyRepair/NormBridge.lean
import_path: LandauDamping.Limit.CauchyRepair.NormBridge
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
tags:
  - landau-damping
  - p15a
  - mixed-norm
  - carrier-bridge
---

# `LandauDamping/Limit/CauchyRepair/NormBridge.lean`

The `ennMixedL2` ↔ `weightedCoeffSq` dictionary. P15a's two headline estimates are proved by
majorant arguments whose engines live on the `ennMixedL2` carrier, while their conclusions are
stated in `sobolevNormQ`, which is built on `weightedCoeffSq`. This is the two-line bridge.

## Main theorems

- `ennMixedL2_weighted_sq` — **the identity, hypothesis-free**: with the weight folded into the
  integrand, `ennMixedL2 (fun k η => ofReal(W k η) * ‖a k η‖ₑ) ^ 2 = weightedCoeffSq W a`. Every
  weight (negative values are killed by `ENNReal.ofReal` on both sides alike), every coefficient
  field, `⊤` a legitimate value on either side.
- `sobolevNormQ_le_of_ennMixedL2_le` — the direction a majorant argument *consumes*: a bound on the
  weighted `ennMixedL2` descends to `sobolevNormQ`. **No finiteness needed** — on the junk branch
  the left side is `0`.
- `weightedCoeffSq_ne_top_of_ennMixedL2_ne_top` — **the same majorant that gives a bound gives
  finiteness, for free.** Every majorant argument in Layer F/H establishes
  `ennMixedL2 (weight.field) <= ofReal C` and then descends by `sobolevNormQ_le_of_ennMixedL2_le`,
  which throws away exactly one fact its consumers need: `sobolevNormQ` is a `toReal`, so a bound on
  it says nothing on the branch where the functional is `top`. `ennMixedL2_weighted_sq` makes the
  recovery a one-liner — the functional **is** the squared `ennMixedL2`. Stated separately from the
  descent so that a landed estimate can expose finiteness as a companion theorem without its own
  statement changing (register entry `MATH-P15a-uniqueness-assembly`, blocker 1).
- `weightedCoeffSq_ne_top_of_ennMixedL2_le` — the same in the shape the majorant arguments produce:
  a bound by `ENNReal.ofReal C` is in particular a bound by something finite. **No sign hypothesis on
  `C`**: if `C < 0` then `ENNReal.ofReal C = 0` and the hypothesis forces the functional to be `0`.
- `ennMixedL2_weighted_eq_ofReal_sobolevNormQ` — the direction a majorant argument *produces*: for a
  field with finite functional, the weighted `ennMixedL2` **is** `ENNReal.ofReal` of its
  `sobolevNormQ`. `hfin` is genuinely needed here: without it the left side is `⊤` while
  `sobolevNormQ` reads its junk value `0`.

## Mathematical role

`lem:P15a-product` and `lem:P15a-commutator` both run the same shape: bound the coefficient field
pointwise by a sheared lattice convolution, apply a Minkowski-type bound in `[0,∞]`
(`Nonlinear.ennMixedL2_enorm_shearConv_le`, `ennMixedL2_shearConv_l2_le`), and read the result as a
`sobolevNormQ` inequality. Everything between the first and last step is unconditional in `ℝ≥0∞`;
this module is where the single descent to `ℝ` happens, and it is why no intermediate step has to
carry a finiteness or summability side condition.

## Downstream users

`CauchyRepair/Product.lean` (items 23–24), `CauchyRepair/Commutator.lean` (items 25–27),
`CauchyRepair/VectorProduct.lean` (items 31–32) and `CauchyRepair/Finiteness.lean` (the four
estimates' finiteness companions, which consume the two `!= top` statements).

## Compatibility notes

- **No `source:` and no `alignment:` rows**, deliberately: nothing here corresponds to a source
  statement. It is carrier bookkeeping, and the P15a tex has no counterpart because it never leaves
  the physical side.
- **Relation to `MATH-P09-carrier-seam`, and it does not fire that trigger.** That entry records
  that the bridge `mixedL2 (weightMul W a) = √((weightedCoeffSq W a).toReal)` "exists in **neither**
  repo". That is still true of the *real-valued* `mixedL2`, which carries **two** junk branches
  (`toReal ⊤ = 0`, and a real `tsum` of a non-summable family is `0`) and so cannot be stated
  without finiteness *and* summability on both sides. At the `ℝ≥0∞` level there are no junk branches
  and the identity is definitional unfolding, which is what this module supplies. The entry's
  trigger is "a P09 instantiation lemma is written against the landed P07/P08 estimates, or either
  estimate is restated at the other carrier" — neither happens here, so the trigger does not fire.
  A future P09 pass still needs the harder real-valued version; that is the entry's actual content
  and it is untouched. **Worth folding into the entry when it is next restated.**
- The `ℝ≥0∞` route is not a convenience: it is what lets the packet's estimates avoid carrying
  absolute-convergence hypotheses through every intermediate step, which is the discipline
  `Gevrey/Nonlinear/Decomposition/ShearSum.lean` established (gate G6-A) and this packet inherits.

## Deferred tasks

None. All three declarations are unconditional in their stated regimes (`ennMixedL2_weighted_sq`
entirely so).
