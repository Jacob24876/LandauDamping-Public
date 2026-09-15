---
module_path: LandauDamping/Base/CoordSobolev/FrechetFromCoord.lean
import_path: LandauDamping.Base.CoordSobolev.FrechetFromCoord
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
source: infrastructure
tags:
  - infrastructure
  - coord-sobolev
  - frechet-derivative
  - smoothness
  - p20
---

# `LandauDamping/Base/CoordSobolev/FrechetFromCoord.lean`

The **reverse** of `WordDeriv.lean`'s norm bridge. `norm_iteratedCoordDerivX_le_norm_iteratedFDeriv`
bounds a coordinate multi-derivative by an `iteratedFDeriv` norm with constant `1`, and its docstring
records that the other direction "is false without a dimensional constant". This module supplies the
other direction **with** the constant.

## The constant, and why it is free where it is used

Expanding each argument of a multilinear map in the standard basis costs a factor `d` per slot, so
the bound is `dⁿ`. That is useless for anything that must be uniform in the order — and it is
exactly right for the single thing this module is built for.

Mathlib's route to smoothness of an infinite sum, `contDiff_tsum`, asks for a majorant
`v : ℕ → ι → ℝ` with `‖iteratedFDeriv 𝕜 k (f i) x‖ ≤ v k i` and **`Summable (v k)` for each fixed
`k`** — summability in the *summation* index, not in the differentiation order. Multiplying order
`k`'s majorant by `dᵏ`, a constant in `i`, preserves that exactly. So the dimensional constant costs
nothing at the point of use.

## Why the series and not the sequence

`ContDiff` does not pass to a pointwise limit, and Mathlib has **no** theorem saying a uniform limit
of smooth functions with uniformly convergent derivatives is smooth:
`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean` concludes nothing stronger than
`HasFDerivAt`/`HasDerivAt` anywhere in the file. What Mathlib *does* have is `contDiff_tsum`, a
Weierstrass M-test for **series**.

A Picard iteration is a telescoping series. That is the whole architectural point: routing the
smoothness of a constructed solution through `c₀ + Σₙ (cₙ₊₁ − cₙ)` reaches a theorem that exists,
where routing it through `lim cₙ` reaches one that does not.

## Main theorems

The multilinear step this module's bridge is built on,
`MultilinearBasisBound.norm_le_of_norm_apply_single_le` — a continuous multilinear map on
`EuclideanSpace ℝ (Fin d)` has `‖f‖ ≤ dⁿ · M` whenever `M` bounds its values on all basis tuples —
was promoted out of this module on 2026-08-28; see "Promotion" below. It is imported from
`AnalysisBase.Analysis.MultilinearBasisBound` and opened unqualified here.

- `norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le` — the bridge: a bound on every coordinate
  multi-derivative **of total order `n`** gives `dⁿ · M` on `iteratedFDeriv ℝ n`. The hypothesis is
  quantified in the shape a per-order envelope hierarchy produces. A word of length `n` has
  multiplicities summing to `n` by `Finset.card_eq_sum_card_fiberwise` on its fibres, and
  `CoordSobolev.iteratedFDeriv_euclid_eq_iteratedCoordDerivX` then identifies the value.
- `contDiff_tsum_of_iteratedCoordDerivX_le` — **the usable form**: `ContDiff ℝ ∞ (fun y => ∑' i, F i y)`
  from per-order summable coordinate-derivative majorants.
- `iteratedCoordDerivX_tsum_of_iteratedCoordDerivX_le` — **its evaluation companion**, under exactly
  the same hypotheses: every `∂_x^β` of the sum *is* the sum of the `∂_x^β`. The theorem above says
  the limit is smooth; this one says what its derivatives are, which is what a telescoping
  construction needs in order to bound them by the limit of the increments' bounds. Three steps:
  `CoordSobolev.exists_word_of_multiplicities` realizes `β` by a word; Mathlib's
  `iteratedFDeriv_tsum_apply` moves the iterated Fréchet derivative through the sum at that order
  (with the same harmless `dᵏ` majorant); and evaluation at the word's basis tuple is a continuous
  **linear** map on multilinear maps, so it passes the `tsum` by `ContinuousLinearMap.map_tsum`.
  This is what discharges P20b's risk R-A6, and it exists because that risk asked for the
  **evaluation** direction of the bridge rather than the norm direction.

## Mathematical role

This is the keystone of P20's remaining critical path, and it is worth being explicit about why,
because the same missing fact blocks two things that looked independent:

* `heqn` at `α ≠ 0` needs the identification of `∂_η^α` of the vector field with its `α`-th moment
  form, whose landed route consumes `ContDiff ℝ ∞` of the solution's velocity fibres
  (`DEC-P20-moment-construction`).
* Layer G needs `FieldTrace.S3RegX` of those same fibres, whose **first** conjunct is
  `ContDiff ℝ ∞` (`MATH-P20-s3regx-no-producer`).

So GATE P20-C's split of Layer G into a separate unit does not decouple it: both units wait on one
fact, and this module is the route to it.

⚠ **This module does not itself discharge either — but P20b Part A now does the first.** The
per-order geometric majorants for the Picard increments are
`Limit.envBound_momentOf_picardIterZero_diff` (blueprint item 30), fed here by
`Limit.contDiff_picardLimitZero_fibre` (item 32) and, through the evaluation companion,
`Limit.tendsto_momentOf_picardIterZero` (item 33). The `S3RegX` producer of Layer G remains open.

## Compatibility notes

- **Namespace.** Top-level `CoordSobolev`, with no `namespace LandauDamping` wrapper, matching
  `WordDeriv.lean` (which is also top-level). This is *not* the convention in `Limit/`, and the
  mismatch is deliberate — a lemma should be reachable by the same unqualified name as the forward
  direction it mirrors.
- The hypothesis of `norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le` is stated at
  `∑ j, β j = n` rather than `≤ n`, since `iteratedFDeriv` at order `n` only ever sees words of
  length exactly `n`.
- `contDiff_tsum_of_iteratedCoordDerivX_le` takes `[CompleteSpace G]`, which `contDiff_tsum` needs
  and the bridge itself does not.

## Promotion

The three remaining theorems are general-purpose — none mentions a Landau-damping object — but sit
beside the forward direction rather than in `AnalysisBase` because `CoordSobolev.iteratedCoordDerivX`
and `Geometry.X` are defined in this repo, and moving a lemma away from its subject is worse than
co-locating it.

`norm_le_of_norm_apply_single_le` was free even of that, and has been promoted (2026-08-28,
register entry `PROM-P20-frechet-from-coord`, now closed) to
`AnalysisBase/Analysis/MultilinearBasisBound.lean` as
`MultilinearBasisBound.norm_le_of_norm_apply_single_le` — statement and proof unchanged, namespace
renamed out of `CoordSobolev` (nothing in it depends on that namespace, and `AnalysisBase/Analysis/`
otherwise organizes one namespace per file).

## Downstream users

`Limit/Existence/HiLimit.lean` — both theorems, at the graded Picard telescope.

## Deferred tasks

`DEC-P20-moment-construction`, `MATH-P20-s3regx-no-producer`. (`PROM-P20-frechet-from-coord` closed
2026-08-28 — see "Promotion" above.)
