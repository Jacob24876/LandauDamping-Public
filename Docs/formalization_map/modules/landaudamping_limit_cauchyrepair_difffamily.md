---
module_path: LandauDamping/Limit/CauchyRepair/DiffFamily.lean
import_path: LandauDamping.Limit.CauchyRepair.DiffFamily
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - velocity-moments
  - uniqueness
---

# `LandauDamping/Limit/CauchyRepair/DiffFamily.lean`

P15a Layer H-D, first seam: what the **difference** of two velocity-moment families inherits.
`thm:P15a-uniqueness` runs its Grönwall on `h(t) = f(t) - g(t)`, and every field estimate the
argument uses is stated about a family carrying the standing regularity data. None of that data is
automatic for a difference — `CoordSobolev.iteratedCoordDerivX` is total, so even its additivity is
conditional on smoothness — so this file derives each piece from the two solutions' own data.

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `iteratedCoordDerivX_sub_fun` — `d_x^alpha` is subtractive on smooth functions, on exactly the
  hypotheses the landed `Limit.iteratedCoordDerivX_add_fun` carries. Route: that lemma at
  `g := (-1) . g`, plus `iteratedCoordDerivX_complex_const_mul` at `c = -1`.
- `iteratedCoordDerivX_sub_fun_of_le` — the same at a **finite** regularity budget: `C^N` of both summands splits `d_x^alpha` for `|alpha| <= N`.
- `S3RegX_sub` — the fibre bundle `FieldTrace.S3RegX` is closed under subtraction. Each of its three
  components is: `ContDiff.sub` for the first, and `Integrable.sub` / `MemLp.sub` for the other two
  after `iteratedCoordDerivX_sub_fun` has split the derivative family.
- `isVelocityMomentFamily_sub` — **item 40**: `IsVelocityMomentFamily` is closed under subtraction,
  the naming equation `d_eta^alpha a_0 = i^{|alpha|} a_alpha` being **linear in the family**.
- `weightedCoeffSq_sub_ne_top` — the weighted coefficient square of a difference is finite when both
  are, via the crude constant `4` of `CylinderFourier.weightedCoeffSq_add_le` (all a finiteness
  statement needs) and `weightedCoeffSq_neg`.
- `integrable_weight_norm_sq_sub` — the fibrewise weighted `L^2` integrability passes to a
  difference, by the crude domination `(W|a-b|)^2 <= 2((W|a|)^2 + (W|b|)^2)`. **No sign hypothesis on
  the weight is needed**: the square `W^2` is nonnegative whatever `W` is.

## Mathematical role

`bareFieldCoeff_l1_le_xlowNorm` and `bareFieldCoeff_l2_weighted_le_xlowNorm`
(`CauchyRepair/FieldXlow.lean`, blueprint items 20-21) bound the two field mode sums by the `X_low`
norm of the family that generates the field. The uniqueness argument needs those bounds for the
**difference** field `E[f - g]`, because the whole point is that the field factor of the linear terms
is `O(||h||_{X_low})` and not `O(M)` — that is what makes the Grönwall quadratic in `h` rather than
linear-with-a-constant. So items 20-21 must be applied to the difference family, and their four
hypothesis slots (`hvel`, `hreg`, `hL2`, `hfin`) are exactly the four facts this file supplies.

**Blueprint finding N1, and it is what buys the unconditional uniqueness theorem.**
`isVelocityMomentFamily_sub` carries **no** term-by-term differentiation license: the `hcomm`
hypothesis of `isVelocityMomentFamily_shearDot` / `isVelocityMomentFamily_unregQuad` (register entry
`MATH-P10-shear-momentderiv`) does not appear, because nothing downstream asks a shear product to
*be* a velocity-moment family — the landed estimates `xlowNorm_shearDot_le`,
`xlowNorm_shearDot_vector_le` and `xlowNorm_commCoeff_le` are `alpha`-wise `Finset` sums over
arbitrary indexed families. This was checked term by term against the difference equation, not
assumed.

## Downstream users

Blueprint items 43-46 (P15a Layer H-D's assembly) — **not landed**; register entry
`MATH-P15a-uniqueness-assembly`. Every hypothesis slot of items 20-21 at the difference family is
discharged by a declaration here, so the assembly cites this file rather than re-deriving.

## Compatibility notes

- **Every item here carries `ContDiff` hypotheses that the source does not state, and they are not a
  weakening.** `CoordSobolev.iteratedCoordDerivX` is total (`fderiv`'s junk value `0` off the
  differentiable set), so `d^alpha(f - g) = d^alpha f - d^alpha g` is *false* without smoothness of
  both summands. This is the same disclosure `Limit/Profile/Defs.lean`'s `iteratedCoordDerivX_add_fun`
  and `iteratedCoordDerivX_dtSymbol_mul` already carry, and `S3RegX`'s own first component supplies
  the hypothesis wherever the bundle is available.
- **Item 40's blueprint signature is landed verbatim**, including its two `ContDiff` slots.
- **`weightedCoeffSq_sub_ne_top` uses the crude `4`, not the sharp triangle inequality.** The sharp
  form is `sobolevNormQ_sub_le` (`Limit/Classes.lean`); a finiteness statement is invariant under any
  finite constant, and the crude route needs no nonnegativity of the weight.
- **`integrable_weight_norm_sq_sub` is stated at the field level, in the shape items 20-21's `hL2`
  slot consumes** (`(W k xi * ||a k xi||)^2` at a frozen lattice point), which is why the weight
  argument is an arbitrary real-valued `W` rather than a `MixedWeight`: the consumer instantiates it
  at `sobolevGevreyWeight q_0 0 0`.
- **Nothing here mentions a field, a potential, a profile or a time.** All five statements are about
  coefficient families, `coeffMeasure` and `iteratedCoordDerivX`.

## Deferred tasks

- `PROM-P15a-shear`: `iteratedCoordDerivX_sub_fun`, `S3RegX_sub`, `weightedCoeffSq_sub_ne_top` and
  `integrable_weight_norm_sq_sub` carry no Landau-damping object. The first two belong with
  `PROM-P10-coordderiv-linear`'s batch (beside `iteratedCoordDerivX_add_fun`, which is itself still a
  promotion candidate in `Limit/Profile/Defs.lean`); the last two with the `Cylinder/Weighted/` layer.
  `isVelocityMomentFamily_sub` stays here — `IsVelocityMomentFamily` is this project's naming
  predicate. Not promoted in this packet.
- The consumer these five exist for — blueprint item 43 (`unreg_lin_pairing_le`) — is not landed. No
  declaration here states any part of it.

## Main helper theorems

- `isVelocityMomentFamilyOn_sub` — finite-range velocity-moment naming is stable under subtraction.
- `isVelocityMomentFamilyOn_sub_of_le` — the same at a **finite** regularity budget: `C^N` of both zeroth fibres suffices for the retained range `Q <= N`, which is the only form the `epsilon` limit can supply (`MATH-R9-limit-class-membership` item (b1)).
