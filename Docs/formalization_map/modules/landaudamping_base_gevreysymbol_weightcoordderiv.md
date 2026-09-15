---
module_path: LandauDamping/Base/GevreySymbol/WeightCoordDeriv.lean
import_path: LandauDamping.Base.GevreySymbol.WeightCoordDeriv
namespace: CylinderFourier
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-symbol-deriv
    declaration: norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le
    status: partial
    divergence: the same bound with the weight coerced to `C`, which is the form item 11a needs
      (its Leibniz step multiplies the weight by a `C`-valued coefficient field). Same
      total-order-constant divergence as the real form below.
  - label: lem:P11-symbol-deriv
    declaration: norm_iteratedCoordDerivX_sobolevGevreyWeight_le
    status: partial
    divergence: the **coordinate multi-index** form of the same bound, which the blueprint listed as
      part of item 10 under the name `abs_iteratedCoordDerivE_sobolevGevreyWeight_le`. It is stated
      at `iteratedCoordDerivX beta` and invokes item 10 at the total order `sum_j beta j`; it is
      therefore weaker than a per-multi-index bound with a `beta`-dependent constant, which the
      source does not need and no consumer reads.
  - label: rem:P14-sign
    source: p14-global-bootstrap-closure
    declaration: norm_iteratedCoordDerivX_sobolevGevreyWeight_le
    status: proved
    divergence: stronger than the source, which claims only the negative-exponent case; the Lean
      statement holds for every real `mu` of either sign, at the same constant.
  - label: rem:P14-sign
    source: p14-global-bootstrap-closure
    declaration: norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le
    status: proved
    divergence: stronger than the source, which claims only the negative-exponent case; the Lean
      statement holds for every real `mu` of either sign, at the same constant.
tags:
  - landau-damping
  - p11
  - p14
  - gevrey
  - symbol-calculus
  - coordinate-derivative
  - carrier-bridge
  - promotion-candidate
---

# The Gevrey–Sobolev weight's coordinate multi-index derivative (P11 item 10, coordinate side)

## Main theorems
- `xToEuclidean_eq_toEuclid` — `FieldTrace.xToEuclidean` and `CoordSobolev.toEuclid d`'s coercion
  are the **same map** `X d → EuclideanSpace ℝ (Fin d)` (both `WithLp.toLp 2`), by `rfl`. Two files
  each needed a name for the identity-on-coordinates re-norming and each introduced its own; this
  records that they are interchangeable instead of leaving a formalizer to wonder.
- `contDiff_sobolevGevreyWeight` — the weight is smooth in the velocity frequency.
- `norm_iteratedCoordDerivX_sobolevGevreyWeight_le` — **`lem:P11-symbol-deriv`, coordinate side**:
  `‖∂^β_coord (Ψ ∘ xToEuclidean)(ζ)‖ ≤ symbolDerivConst (∑ β) μ p r · Ψ(k, xToEuclidean ζ)`.
- `norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le` — **the `ℂ`-valued form, which is what
  item 11a actually consumes**, its Leibniz step multiplying the weight by a `ℂ`-valued coefficient
  field.

## Mathematical role
Item 10 bounds the **iterated Fréchet** derivative of the weight; the Sobolev norms this repository
uses (`CoordSobolev.etaSobolevNormSq`, `FieldTrace.S3RegX`) are built from the **coordinate
multi-index** derivative on the sup-normed carrier `Geometry.X d`. This is the bridge, and it is the
last input `lem:P11-sup` (item 11a) was missing.

## Compatibility notes
**The `ℂ` coercion cost nothing, against expectation.** This step was expected to need a
coordinate-side induction commuting `Complex.ofReal` past `iteratedCoordDerivX` — a third piece of
base infrastructure in the same family as the Leibniz rule and the word bridge. It does not:
`Complex.ofRealLI : ℝ →ₗᵢ[ℝ] ℂ` is a **linear isometry**, and Mathlib's
`LinearIsometry.norm_iteratedFDeriv_comp_left` says a linear isometry on the left does not change
the norm of any iterated Fréchet derivative. Doing the coercion on the *Fréchet* side — where that
lemma lives — and only then crossing to coordinates makes the `ℂ` case a two-line corollary of the
real one. Recorded because the expensive route was the obvious one.

**A bridge, not a second induction.** `CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv`
gives the forward domination `‖∂^β_coord‖ ≤ ‖iteratedFDeriv (∑ β)‖` (through
`exists_word_of_multiplicities` and the fact that the coordinate basis vectors are unit), so item 10
transfers by composition with no coordinate-side re-derivation. The alternative — re-running items 9
and 10 on `iteratedCoordDerivX` via the degree-one `leibniz_iteratedCoordDerivX_coord_smul` — was
priced and rejected: it duplicates two landed inductions.

**Only the forward direction exists.** The reverse bound
`‖iteratedFDeriv m F‖ ≤ C Σ_{|β|=m}‖∂^β F‖` is a supremum over *all* unit vectors rather than over
basis words and is false without a dimensional constant. So estimates are carried on
`iteratedFDeriv` and pushed *down* to the coordinate norms, never pulled up — which is the direction
items 9 and 10 are stated in, deliberately.

The hypotheses are exactly item 10's: `p ≤ 1`, with no `0 < p` and no `0 ≤ r` (item 10 was measured
not to need either).

**Landed-statement edit, P14 item 18 (`rem:P14-sign`).** This paragraph previously read "The
hypotheses are exactly item 10's: `0 ≤ μ` and `p ≤ 1`, …", and both theorems opened
`{mu p r : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1)`. `psiSup` now carries `|μ|`, so item 10 admits a
**negative** Gevrey rate at the same constant and both corollaries lost `hmu`, which they only
forwarded. Values are unchanged on `μ ≥ 0`, so no landed consumer's bound moved. The consumer of
the negative case is `LandauDamping.norm_iteratedCoordDerivX_muInv_le` in
`Base/GevreySymbol/MuInverse.lean` (`cor:P14-mu-deriv`).

## Downstream users
`lem:P11-sup` (items 11a–11b), and through it `thm:P11-initial` (item 14), `lem:P11-profiles`
(item 19's bound) and `thm:P11-easy` (item 23). None landed yet.

## Deferred tasks
`PROM-P11-symbol`: promotion material with the rest of `Base/GevreySymbol/`. Note this file couples
the batch to `FiberSobolev/SupEmbedding.lean` (for `xToEuclidean`) as well as to `CoordSobolev/`, so
it moves with the `DEC-6` cut rather than independently.
`MATH-P11-symbolderiv`: item 10's multi-index corollary is built in both the real and the `ℂ` form,
so **both** of item 11a's carrier steps are now resolved. What remains for 11a is the assembly; see
the register entry for its four steps.
