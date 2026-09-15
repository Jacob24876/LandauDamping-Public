---
module_path: LandauDamping/Base/MixedL2Sum.lean
import_path: LandauDamping.Base.MixedL2Sum
namespace: CylinderFourier
dependency_layer: FunctionSpaces
status: production
tags:
  - mixed-l2
  - minkowski
  - triangle-inequality
  - tsum
  - eLpNorm
  - toreal-top-trap
  - mathlib-gap
  - promotion-candidate
---

# Norm arithmetic for the mixed `ℓ²_k L²_η` norm

Three facts about `CylinderFourier.mixedL2` that `AnalysisBase` does not carry: a scalar pulls out,
the countable `ℓ²` Minkowski inequality, and the finite triangle inequality it gives.

## Main theorems

- `summable_and_sqrt_tsum_sq_add_le` — **countable `ℓ²` Minkowski**, in the `Real.sqrt`/natural-square
  spelling: `√(∑' i, (a i + b i)²) ≤ √(∑' i, a i²) + √(∑' i, b i²)` for nonnegative square-summable
  families, with the square-summability of `a + b` in conclusion position. Mathlib's
  `Real.Lp_add_le_tsum_of_nonneg` at `p = 2` after two exponent conversions.
- `fiberL2_const_mul`, `mixedL2_const_mul` — a complex constant scales each fiber norm and the mixed
  norm by its modulus. Hypothesis-free: on the junk branches both sides are `0`.
- `memLp_summable_and_mixedL2_add_le` — **the triangle inequality, two summands**, with the `L²`-ness
  of each fiber of the sum and the square-summability of the family in conclusion position.
- `memLp_summable_and_mixedL2_sum_le` — the same over a `Finset`, by induction on the `Finset`.

## Mathematical role

The mixed norm is `√(∑'_k ‖F k‖_{L²_η}²)`, i.e. the `ℓ²(ℤ^d; L²(ℝ^d))` norm written on bare
functions. Its triangle inequality is therefore two inequalities composed: `eLpNorm_add_le` in the
velocity variable, fibrewise, and `ℓ²` Minkowski in the lattice variable. Neither half is hard; the
reason the file exists is that neither is in the base library.

### Why the finiteness is in conclusion position everywhere

`fiberL2` is `(eLpNorm …).toReal` and `mixedL2` is `√(∑' k, fiberL2 · k ^ 2)`, so both carry a silent
junk branch: a non-`L²` fiber reads `0` because `(⊤).toReal = 0`, and a non-summable family of
fibers reads `0` because a real `tsum` of a non-summable family is `0`. The triangle inequality is
therefore **false** without finiteness — take the summands supported on disjoint finite sets of modes
and one of them outside `ℓ²_k`, and the right-hand side collapses while the left need not.

So the hypotheses carry the finiteness of the summands and the **conclusions carry it for the sum**,
which is what lets several of these compose without re-deriving it. This is the same discipline
`def:P08-mult`'s two forms already follow in `Gevrey/Nonlinear/VelocityWeight.lean`, and it is the
fifth site of a trap this repository has been bitten by.

## Why it lives under `Base/` — and why it should not stay there

**A promotion candidate, on the same footing as `CountableMinkowskiL2`.** Nothing here mentions a
lattice weight, a regularizer, a Fourier transform or Landau damping: it is arithmetic of one norm
on one function space, and it would read the same in any development that has that norm. It is
stated in namespace `CylinderFourier`, beside the definitions it is about, so promotion into
`AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/FiberNorm.lean` (or a sibling of it) is a file
move with no renaming.

It sits here rather than there only to avoid blocking P08 slice 4 on a cross-repository edit —
the same call `Base/OneDimBracketIntegral.lean`, `Base/CountableMinkowskiL2.lean`,
`Base/MultiIndex.lean` and `Base/CoordSobolev/` all got, and it joins the `M-batch` promotion.

Contrast `Base/CountableMinkowskiL2.lean`, which is a *different* inequality despite the similar
name: that one bounds the `eLpNorm` of a pointwise `tsum` of functions (Minkowski **inside** one
`L²`), while this one bounds the `ℓ²`-over-modes norm of a finite sum of coefficient fields. Neither
implies the other.

## Downstream users

`Gevrey/Nonlinear/VelocityNorm.lean` (P08 blueprint items 37 and 41): `eq:P08-vSeps` writes a
weighted coefficient field as a `Finset.Iic`-indexed sum and each summand is separately controlled,
which is exactly `memLp_summable_and_mixedL2_sum_le` plus `mixedL2_const_mul` for the unimodular
factor `i^{|β|}`.

## Compatibility notes

- Imports `Mathlib` and `AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.FiberNorm` only. Nothing
  from this repository — which is the strongest evidence for the promotion claim above.
- **No `alignment:` rows, and no `source:`.** These declarations formalize no labelled result in any
  packet; they are norm arithmetic the Lean needs and the papers write as "by the triangle
  inequality". Same treatment as `CountableMinkowskiL2` and `MultiIndex`. The labelled results that
  consume them are `eq:P08-vSeps-norm` and `lem:P08-H1`, whose rows live on
  `landaudamping_gevrey_nonlinear_velocitynorm.md`, where the analysis is.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Queued for promotion to `AnalysisBase`** with the `M-batch`. The only question at promotion time
  is whether `summable_and_sqrt_tsum_sq_add_le` belongs beside `mixedL2` at all or one layer down
  beside the real-sequence lemmas — it mentions neither the lattice nor `L²`.
