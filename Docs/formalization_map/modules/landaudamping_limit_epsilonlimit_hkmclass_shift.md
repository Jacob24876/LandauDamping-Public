---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/Shift.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.Shift
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - multi-index
  - sobolev-embedding
  - uniqueness
---

# The shifted velocity-moment family

## Main theorems

- `sum_add_multiIndex` — the total degree of a sum of multi-indices is the sum of the total degrees.
- `add_mem_multiIndexLeDeg` — `β + γ` is retained at order `Q` exactly when `|β| + q ≤ Q` and `|γ| ≤ q`; the degree budget of the whole packet, carried as one named lemma.
- `sum_multiIndex_add_single` — bumping one coordinate bumps the total degree by one.
- `contDiff_moment_fibre` — **every named moment fibre is smooth**, not only the zeroth: `a β` is `(i^{|β|})⁻¹` times an iterated coordinate derivative of `a 0`.
- `contDiff_moment_fibre_of_le` — the same at a **finite** budget: `C^N` of the zeroth fibre gives `C^n` of the `β`-th whenever `|β| + n ≤ N`, which is the only form available at the `ε` limit (`MATH-R9-limit-class-membership` item (b1)).
- `coordDerivX_moment` — one coordinate derivative of a named moment is the next moment, `∂_i a_β = i·a_{β+e_i}`.
- `iteratedCoordDerivX_moment` — the same at an arbitrary multi-index, by induction on `|γ|`.
- `isVelocityMomentFamilyOn_shift` — **the shifted family `γ ↦ a (β + γ)` is again a velocity-moment family**, of order `q`, whenever `|β| + q ≤ Q`.

## Mathematical role

`FieldTrace.fiber_sup_le_moment_sum_on` produces a pointwise bound on the **zeroth** member of a
velocity-moment family, paid for by the `L²` fibres of the members up to order `q`. Every use of it
in this development is therefore at `α = 0`, and `Limit/EpsilonLimit/PointwiseRep.lean` records that
as a locked scope decision: "`RegClass`'s smoothness bundle (`hS3`) and the dimension arithmetic
`d < 2⌊m⌋` are tight at `α = 0` and fail for `|α| ≥ 1`, so no retained `α ≠ 0` admits this route."

That reading is too pessimistic, and this module is the correction. Shifting the base index is free:
if `a` names its moments through degree `Q`, then `γ ↦ a (β + γ)` names *its* through degree
`Q − |β|`, and its zeroth member is `a β`. So the embedding applies verbatim at `a β`, at the single
arithmetic price `|β| + q ≤ Q` in place of `q ≤ Q`. The two inputs the shifted family needs beyond
the shifted naming equations — smoothness of the `β`-fibre, and its `L²` fibre control — are
`contDiff_moment_fibre` here and `RegClass.hL2` (quantified over *all* retained `α` already)
respectively.

The proof of `iteratedCoordDerivX_moment` deliberately peels one **outermost** derivative at a time
through `FieldTrace.iteratedCoordDerivX_add_single`, never permuting two coordinate derivatives. It
therefore uses no Clairaut argument, only smoothness of the base fibre. (For the `ε`-limit family,
which is not `C^∞`, even that is too much; the Clairaut-free *and* smoothness-free replacement is
`HkmClass/Fold.lean`.)

## Interval and regime

No time, no regularization scale, no weight: every statement is at one frozen coefficient family,
one frozen lattice mode, and every velocity frequency. The only side condition is the degree budget
`|β| + q ≤ Q`.

## Downstream users

`HkmClass/MomentTrace.lean` (the Sobolev sup trace at a retained moment),
`HkmClass/MomentRep.lean`, `HkmClass/Naming.lean`, and `HkmClass/Uniqueness.lean`, where
`contDiff_moment_fibre` discharges the two fibrewise-continuity hypotheses of
`Limit.unreg_uniqueness_pointwise` from the class itself.

## Compatibility notes

- Nothing here is Landau-damping-specific: it is multi-index calculus about
  `CoordSobolev.iteratedCoordDerivX` and `Limit.IsVelocityMomentFamilyOn`. Promotion to
  `AnalysisBase` is registered as `PROM-R9-shifted-moment-family`.
