---
module_path: LandauDamping/Base/CoordSobolev/LeibnizProduct.lean
import_path: LandauDamping.Base.CoordSobolev.LeibnizProduct
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
source: p11-density-source-easy-terms
tags:
  - coordinate-derivative
  - multi-index
  - leibniz
  - normed-algebra
  - sup-norm
  - d1-promotion-candidate
---

# The multi-index Leibniz (product) rule for `d_x^beta`

For `C^inf` factors `f, g : X d -> A` valued in an arbitrary real normed algebra,

```
d_x^beta (f . g) = sum_{gamma <= beta} C(beta,gamma) . d_x^gamma f . d_x^{beta-gamma} g ,
C(beta,gamma) = prod_j C(beta_j, gamma_j) ,
```

with `beta - gamma` pointwise **truncated `N` subtraction** (harmless: the sum runs over
`gamma in Finset.Iic beta`), together with the norm bound estimates actually consume, its uniform
corollary `2^{|beta|} A B`, the `C`-cast restatement, and the two `l^2`-carrier transports.

**No `alignment:` rows.** No labelled statement is formalized here; every item of
`_formalization/coordsobolev_leibniz.blueprint.md` carries `faithfulness: helper`. Same shape as
`Gevrey/Nonlinear/Witness/Drift.lean`'s page. The `source:` key names the packet whose attempt
*found* the gap (P11 item 11a), not a paper statement this module proves -- there is none.

## Main theorems

- `coordDerivX_mul` -- the one-step product rule `d_i (f g) = d_i f . g + f . d_i g`, at a general real normed algebra, both factors merely differentiable at the point. **Moved** here from `Gevrey/Nonlinear/Witness/Drift.lean` and generalized from `C`.
- `coordDerivX_finset_sum` -- `coordDerivX` is additive over a `Finset` sum, given differentiability of every summand at the point. **Moved** here from `Gevrey/Nonlinear/Witness/Lift.lean` and generalized from `C` to any real normed space.
- `differentiableAt_nsmul` -- `private`; an `N`-scaled field is differentiable, routed through the `R`-scaling so that no `ContinuousConstSMul N _` instance is needed. Used only to feed `coordDerivX_finset_sum` inside the induction.
- `coordDerivX_nsmul` -- a natural-number scalar passes through `coordDerivX`. Its own lemma because the coefficient `MultiIndex.sum_Iic_add_single` produces is an `N`-smul, while `ChainRule.lean`'s `coordDerivX_const_smul` is an `R`-smul with a *global* `Differentiable` hypothesis.
- `leibniz_iteratedCoordDerivX_mul` -- **the rule**, by induction on `|beta|`: peel one derivative with `iteratedCoordDerivX_add_single`, differentiate the `Finset.Iic` sum termwise, reindex with `MultiIndex.sum_Iic_add_single` at the *shifted* target exponent.
- `norm_iteratedCoordDerivX_mul_le` -- the Leibniz norm bound, the form estimates consume. An inequality because submultiplicativity is all a `NormedRing` gives.
- `leibniz_iteratedCoordDerivX_mul_complex` -- the `C` restatement with the coefficient as a cast rather than an `N`-smul, which is the spelling a `Gevrey/Nonlinear/*` consumer can `rw` with.
- `norm_iteratedCoordDerivX_mul_le_of_bounds` -- **the uniform bound** `|d^beta (f g)(x)| <= 2^{|beta|} (A B)`, with `A` and `B` bound *outside* the multi-index and the point.
- `euclidCoordDerivFamily_mul` -- the rule on the `l^2` carrier, through the change of norm `toEuclid`.
- `norm_euclidCoordDerivFamily_mul_le` -- and its norm bound.

## Mathematical role

The product rule for the repository's *own* coordinate multi-index derivative -- the derivative
every `W^{q,2}`-style norm in `Base/CoordSobolev.lean` and `Base/FieldTrace/FiberSobolev/` is built
from (`etaSobolevNormSq`, `S3RegX`). Any packet that estimates a Sobolev norm of a **product** needs
it; P11 item 11a is merely the first, and it is the item that filed
`MATH-coordderiv-leibniz` after tracing its obstacle to this exact missing statement.

Two things make the proof short rather than the "comparable to P11 items 9 and 10 together" the
register entry priced. First, the route the entry sketched -- a one-dimensional iterated Leibniz,
then a fold induction over `List.finRange d` with Clairaut commutation -- is **not needed**: the
combinatorial engine landed in P08 slice 4 (`MultiIndex.prod_choose_add_single`,
`sum_Iic_add_single`, `add_single_sub_of_le`) already does the whole reindexing at a multi-index, so
the analysis is a single-step induction on the total degree with `iteratedCoordDerivX_add_single`
peeling one derivative. Second, the identical induction was already landed twice
(`Gevrey/Nonlinear/VelocityExpansion.lean`'s `srcFourierVelocityMul_sepsSymbol_expand`, and
`ChainRule.lean`'s `iteratedCoordDerivX_add`), so neither the `Function.update` bookkeeping nor the
`Finset.Iic` reindexing had to be invented a third time.

The one delicate step is that `MultiIndex.sum_Iic_add_single` must be instantiated at the
**shifted** target exponent `T gamma = d^gamma f (x) . d^{(beta' + e_i) - gamma} g (x)`, not at
`beta' - gamma`: the shifted summand then reconciles by `add_single_sub_add_single` (no hypothesis)
and the unshifted one by `add_single_sub_of_le` (hypothesis `gamma <= beta'`, read off
`mem_Iic_pi`). The hypothesis is what guards the truncated `N` subtraction and is not discharged by
`simp`.

`MultiIndex.sum_Iic_prod_choose` (`= 2^{|beta|}`, landed with this module in `Base/MultiIndex.lean`)
is what turns the bound into a constant. It is the only non-analytic input to the uniform corollary.

## Downstream users

None yet. P11 items 11a/11b are the commissioned consumers: they bound
`d^beta (Psi . ahat_0)` in terms of `d^gamma Psi` (P11 item 10,
`CylinderFourier.norm_iteratedFDeriv_sobolevGevreyWeight_le`) and
`d^{beta-gamma} ahat_0`, and `norm_iteratedCoordDerivX_mul_le` /
`norm_iteratedCoordDerivX_mul_le_of_bounds` are the intended interface. `FiberSobolev`'s
`S3RegX q g` is *by definition* `ContDiff R inf g and ...`, so both smoothness hypotheses are
discharged from the consumer's existing regularity bundle with no new obligation.

## Compatibility notes

**Gate A: a general real normed algebra, not `C`-only.** `[NormedRing A] [NormedAlgebra R A]`
supplies `NormedAddCommGroup A` and `NormedSpace R A`, so `coordDerivX`/`iteratedCoordDerivX`
accept it; the statements therefore cover `R`, `C` and any operator algebra a later packet brings.
`A` is **not** assumed commutative, so the factor order `d^gamma f . d^{beta-gamma} g` is part of
every statement and must not be flipped -- correspondingly `coordDerivX_mul` is proved from
Mathlib's `HasFDerivAt.mul'` (the non-commutative product rule, whose derivative is
`f x . b' + a' <. g x` in `RightActions` notation) rather than from `HasFDerivAt.mul`, which needs
a `NormedCommRing`. Submultiplicativity is all a `NormedRing` gives, which is why the norm items
are inequalities; at `A = C` they are equalities.

**`ContDiff R inf` on both factors is a hypothesis, not a weakening.** `iteratedCoordDerivX` is
total and junk-tolerant (`fderiv` is `0` off the differentiability set), so the multi-index identity
is *false* without it -- the same argument `Base/CoordSobolev/Leibniz.lean` records for the
degree-one case. Only the three one-step lemmas are at pointwise `DifferentiableAt`, deliberately:
that is the strength the induction needs at each summand. The order is `inf` rather than a finite
`C^m` only because the ambient Clairaut/peeling chain (`PullbackField/ChainRule.lean`) is stated at
`inf`; `MATH-P07-normseam` carries what a finite-order version costs.

**Gate P: a new file, not an addition to `Leibniz.lean`.** That module's one idea is the degree-one
case `d^alpha (xi_j . f)`, which is not a special case of the rule here in either direction -- it
multiplies by a *coordinate function*, not by a `C^inf` factor -- and `Leibniz.lean` is already 248
lines.

**Gate M: the two `Witness` duplicates were moved, not duplicated.**
`LandauDamping.Nonlinear.Witness.coordDerivX_mul` (`Witness/Drift.lean`) and
`...coordDerivX_finset_sum` (`Witness/Lift.lean`) were exact `C`-valued instances of items 1 and 2.
They are **deleted** from those files and their five call sites re-pointed at the
`CoordSobolev.`-qualified generalizations (`Drift.lean`'s `shiftedVelocityDeriv_mul` x2 and
`shiftedVelocityDeriv_finset_sum` x2, `Lift.lean`'s `coordDerivX_lift` x1); both files gained
`import LandauDamping.Base.CoordSobolev.LeibnizProduct`. Their pages are edited in the same commit,
and the promotion claim moves with them: they leave `PROM-P08-base`'s pile and join
`M-batch`/`M-4-pile`, so the two piles do not double-count.

Imports `LandauDamping.Base.CoordSobolev.Separable` (for `euclidCoordDerivFamily` and
`contDiff_comp_toEuclid`) and `LandauDamping.Base.MultiIndex`, hence transitively
`Base/FieldTrace/PullbackField/ChainRule.lean`. That is *up* the current file tree but not up the
promotion tree, exactly as for `Leibniz.lean` and `Separable.lean`: `M-4-pile` already records that
all of `ChainRule.lean` is general `coordDerivX` calculus queued to travel with `M4`.

Stated over `Geometry.X d = Fin d -> R` with Mathlib's Pi **sup** norm, because that is what
`iteratedCoordDerivX` is defined on; the `l^2` transports are the two `euclidCoordDerivFamily`
items.

## The rule is now proved at a finite order (2026-09-06)

- `leibniz_iteratedCoordDerivX_mul_of_le`, `norm_iteratedCoordDerivX_mul_le_of_le` — the
  multi-index Leibniz rule and its norm bound at `C^N` with `|β| + 1 ≤ N`, one order above the
  degree being differentiated (Mathlib's Clairaut budget in the ambient peeling chain).
- `leibniz_iteratedCoordDerivX_mul` and `norm_iteratedCoordDerivX_mul_le` are now **specializations
  of those**, not separate proofs, so nothing is duplicated and every existing caller is unchanged.

Added when item (a) of `MATH-R9-limit-class-membership` finitized `FieldTrace.S3RegX`, whose
regularity clause is what the `lem:P11-sup` chain feeds to this rule. Promotion candidate:
`PROM-R9-finite-order-coord-calculus`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. `leibniz_iteratedCoordDerivX_mul`,
  `MultiIndex.sum_Iic_prod_choose` and `norm_iteratedCoordDerivX_mul_le_of_bounds` are audited in
  `Meta/AxiomsAudit.lean`.
- `MATH-coordderiv-leibniz` **closes** with this landing; its trigger
  (`leibniz_iteratedCoordDerivX_mul|iteratedCoordDerivX_mul` absent under
  `LandauDamping/Base/CoordSobolev`) fires on the way, and the entry is resolved in the same commit.
- **`MATH-coordderiv-leibniz-smul`** is the deliberate exclusion: the `smul` form (real scalar
  weight times a vector-valued field) is *not* an instance of the algebra form -- a real scalar
  acting on a normed space is not an algebra product -- so it costs a second run of the same
  induction with `HasFDerivAt.smul`. No consumer exists; the signature is probe-elaborated so a
  later packet needs no re-plan.
- The `FieldTrace.iteratedCoordDerivE` spelling (which P11 items 10/11a are stated in) is **not**
  covered here and cannot be: `iteratedCoordDerivE` is declared in
  `Base/FieldTrace/FiberSobolev/BracketWeight.lean`, *above* `Base/CoordSobolev/`, so importing it
  would invert the layer. The crossing is two rewrites at the consumer
  (`FieldTrace.iteratedCoordDerivX_eq_E`, then the norm bound here);
  `HYG-coordderiv-three-spellings` carries the seam.
- No **reverse** Fréchet domination `|iteratedFDeriv m F| <= C sum_{|beta|=m} |d^beta F|` was
  built. It is still absent and still not needed: the point of these items is that the chain now
  stays on the coordinate side end to end.
- `differentiableAt_nsmul` is `private` because it has exactly one use, inside the induction. It is
  not a declined generalization -- the statement is already general in the codomain and in `n` -- and
  it exists only because `DifferentiableAt.const_smul` at `R = N` would want a
  `ContinuousConstSMul N A` instance that is not synthesized, so the proof routes through the
  `R`-scaling instead. If a second consumer ever needs it, make it public rather than copying it.
- **One measured hazard for consumers, recorded because it cost a call site.** At `A = C` the
  `NormedAddCommGroup C` / `NormedSpace R C` instances reached through `NormedRing`/`NormedAlgebra`
  are defeq to but **not syntactically equal** to the ones synthesized directly, so `rw` with
  `coordDerivX_mul` (or with `leibniz_iteratedCoordDerivX_mul`) reports *"did not find an occurrence
  of the pattern"* on a goal that visibly contains it. `exact` succeeds where `rw` cannot: name the
  instance as a `have` in the local context and rewrite with that. This is what
  `leibniz_iteratedCoordDerivX_mul_complex` is proved by (a `calc`, not a `rw`) and what
  `Witness/Drift.lean`'s `shiftedVelocityDeriv_mul` had to do at the two re-pointed call sites. It is
  the same hazard AGENTS.md records for `pullback_coordDerivX_v`, one layer down.
- Promotion: general `coordDerivX` calculus with no field, mode, weight, parameter or Fourier
  content, so it travels with `M4` (`M-batch`, `M-4-pile`), as a file move with no statement change.
