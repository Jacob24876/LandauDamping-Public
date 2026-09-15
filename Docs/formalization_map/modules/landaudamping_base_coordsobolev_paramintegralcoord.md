---
module_path: LandauDamping/Base/CoordSobolev/ParamIntegralCoord.lean
import_path: LandauDamping.Base.CoordSobolev.ParamIntegralCoord
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
source: infrastructure
tags:
  - infrastructure
  - coord-sobolev
  - frechet-derivative
  - smoothness
  - parametric-integral
  - p20b
---

# `LandauDamping/Base/CoordSobolev/ParamIntegralCoord.lean`

**Keystone 2 of P20b, part 2.** Part 1 (`ParamIntegral.lean`) proves `ContDiff ℝ ∞` of a parametric
interval integral from bounds on `iteratedFDeriv`. This module restates it with hypotheses in terms
of `CoordSobolev.iteratedCoordDerivX`, and adds the identity that moves `∂_x^β` inside the integral.
The split from part 1 is by size only.

## Why the coordinate form is the one that gets used

`iteratedCoordDerivX` is a *scalar*-valued fold, so "continuous in the time at each frozen frequency"
is a statement about ordinary functions — and it is exactly what the iterate class of a Picard
construction carries (`Limit.RegIterZero.hlip` plus `hfib`, generalized per order). Part 1's
corresponding hypothesis is about `ContinuousMultilinearMap`-valued functions, which **no** class in
either repository carries.

## The bridge, and why it is cheap

`MultilinearBasisBound.norm_le_of_norm_apply_single_le` (promoted 2026-08-28 to
`AnalysisBase/Analysis/MultilinearBasisBound.lean`, register entry `PROM-P20-frechet-from-coord`,
imported and opened unqualified here) says a continuous
multilinear map on `EuclideanSpace ℝ (Fin d)` obeys `‖f‖ ≤ dⁿ · M` whenever `M` bounds its `dⁿ`
values on basis tuples, and `CoordSobolev.iteratedFDeriv_euclid_eq_iteratedCoordDerivX` identifies
those values as the coordinate multi-derivatives. So continuity in the time of finitely many
**scalar** quantities is continuity of the multilinear map, via a `Finset.sum` majorant over the
words `Fin n → Fin d`.

⚠ **The subtraction is performed on the multilinear maps, not on the functions.** That is what keeps
this argument short: `‖iteratedFDeriv ℝ n (F s) ξ − iteratedFDeriv ℝ n (F s₀) ξ‖` is a norm in the
space of multilinear maps, and `ContinuousMultilinearMap.sub_apply` evaluates the difference
pointwise. No `iteratedFDeriv_sub_apply` is needed, and — the part that would have cost most — **no
linearity of `iteratedCoordDerivX` on a difference of `ContDiff` functions** is needed either.

## The second mechanism: the Fréchet derivative *is* the coordinate vector

On the sup-normed carrier `Geometry.X d = Fin d → ℝ`,

    fderiv ℝ f ζ = ∑ i, (ContinuousLinearMap.proj i).smulRight (coordDerivX i f ζ) ,

**unconditionally** — both sides are total, and at a point of non-differentiability both are `0`.
That identity is what makes `s ↦ fderiv ℝ (F s) ζ` continuous in the time from *coordinate*
continuity alone, which is the measurability slot part 1's interchange asks for, and it also gives
the order-one norm bound `‖fderiv ℝ f ζ‖ ≤ d · max_i ‖coordDerivX i f ζ‖`.

## Main theorems

- `contDiff_intervalIntegral_of_iteratedCoordDerivX_bound` — keystone 2 in coordinate form:
  `ContDiff ℝ ∞ (fun ζ : X d => ∫ s in t0..t, F s ζ)` from `ContDiff ℝ ∞ (F s)` on the interval,
  time-continuity of every `iteratedCoordDerivX β (F s) ζ`, and a per-total-order bound
  `B (∑ j, β j)`. Transported to part 1 through the change of norm `toEuclid`, at the dominator
  `fun n => dⁿ · max 0 (B n)`.
- `coordDerivX_intervalIntegral` — one derivative under the integral sign. `coordDerivX j g ζ` is
  `fderiv ℝ g ζ` evaluated at `coordinateDirection j` by definition, so part 1's interchange plus
  `ContinuousLinearMap.intervalIntegral_comp_comm` at the evaluation
  `ContinuousLinearMap.apply ℝ ℂ (coordinateDirection j)` moves it inside.
- `iteratedCoordDerivX_intervalIntegral` — every multi-index. Induction on the total order `∑ j, β j`,
  peeling one coordinate with `FieldTrace.iteratedCoordDerivX_add_single` (whose `ContDiff ℝ ∞` of the
  integral is item 3) and then applying item 4 at the peeled index to
  `s ↦ iteratedCoordDerivX β' (F s)`.

- `fderiv_eq_sum_coordDerivX` — the unconditional coordinate decomposition of `fderiv` on `X d`. **Public since R9 Stage 1d** (was `private`): `Limit/EpsilonLimit/HkmClass/Naming.lean` passes a Fréchet derivative through an `ε → 0` uniform limit, and the candidate limiting derivative has to be assembled from the limiting first moments one coordinate at a time. No statement changed.
- `norm_projSmulRight_le` — `‖(proj i).smulRight g‖ ≤ ‖g‖` on the sup norm, by `ContinuousLinearMap.opNorm_le_bound` and `norm_le_pi_norm`. **Public since R9 Stage 1d**, for the same reason: it is what turns uniform convergence of the coordinate derivatives into uniform convergence of the Fréchet derivatives.

## Private scaffolding lemmas

- `continuousOn_iteratedFDeriv_of_coord` — the bridge described above, and the only genuinely new
  analytic step of the two modules.
- `norm_fderiv_le_of_coordDerivX_le` — the order-one norm bound `‖fderiv ℝ f ζ‖ ≤ d · C`.
- `continuousOn_fderiv_of_coordDerivX` — time-continuity of `fderiv` from time-continuity of the `d`
  coordinate derivatives, through `ContinuousLinearMap.smulRightL`.

## Compatibility notes

- **Namespace.** Top-level `CoordSobolev`, no `namespace LandauDamping` wrapper, matching part 1.
- ⚠ **`coordDerivX_intervalIntegral` quantifies its coordinate-continuity hypothesis over every
  `i : Fin d`**, not only over the differentiated coordinate `j`, because assembling
  `fderiv ℝ (F s) ζ` needs all `d` of them. Its only consumer
  (`iteratedCoordDerivX_intervalIntegral`) supplies the whole family, so this costs nothing
  downstream. Disclosed as a helper adjustment; no source `label:` is involved.
- ⚠ **`contDiff_intervalIntegral_of_iteratedCoordDerivX_bound` carries no nonnegativity hypothesis on
  `B`.** The transport to part 1 goes through `max 0 (B n)`, whose nonnegativity is free; dropping the
  hypothesis is a strengthening, so no caller is harmed. (It is also *necessary* to drop it or to
  guard with `max`: at `d = 0` no multi-index realizes a positive total order, so a hypothesis of the
  form `∀ β, 0 ≤ B (∑ j, β j)` says nothing about `B n` for `n ≥ 1`.)
- The target of item 3 is `{G : Type}` rather than `Type*`, forced by part 1's single-universe
  restriction at `E := EuclideanSpace ℝ (Fin d)`. Items 4 and 5 are at `ℂ`, where `coordDerivX`'s
  consumers live.

## Promotion

Register entry `PROM-P20b-param-integral`, together with part 1. Item 5 additionally extends
`PROM-P10-coordderiv-linear`'s inventory (`iteratedCoordDerivX` calculus with no Landau-damping
content; destination `Base/CoordSobolev/`, same batch, same blocker — `iteratedCoordDerivX` is
declared in this repository).

## Downstream users

The graded Picard iteration of `Limit/Existence/` (P20b Layers I4–I6): item 3 gives `ContDiff ℝ ∞` of
the Duhamel fibre and item 5 is what turns `∂_η^β` of the Duhamel formula into the order-`β` Duhamel
formula.

## Deferred tasks

`PROM-P20b-param-integral`, `PROM-P10-coordderiv-linear`.
