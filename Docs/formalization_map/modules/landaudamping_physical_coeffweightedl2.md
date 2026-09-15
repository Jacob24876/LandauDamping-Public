---
module_path: LandauDamping/Physical/CoeffWeightedL2.lean
import_path: LandauDamping.Physical.CoeffWeightedL2
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - plancherel
  - fourier-multiplier
  - uniqueness
  - physical-side
---

# The weighted coefficient square of the physical analysis map

## Main theorems

- `PhysL2Data` — the four hypotheses `Limit.mixedCoeffSquare_physCoeff` consumes (continuity,
  fibrewise `2π`-periodicity, `L¹`, `L²`), in one object, with
  `PhysL2Data.mixedCoeffSquare` and `PhysL2Data.aemeasurable_enorm_sq` reading off what the
  bookkeeping needs.
- `weightedCoeffSq_le_of_pointwise` — the `ℝ≥0∞` bookkeeping: a pointwise bound by `2d + 1`
  coefficient squares integrates and sums.
- `sobolevWeight_sq_mul_le` — the pointwise bound, where the two multipliers are spent.
- `weightedCoeffSq_physCoeff_le` — **the deliverable**, the weighted coefficient square bounded
  by the `L²` norms of `u` and of its `2d` pure derivatives of order `n`, for every weight order
  `σ ≤ n`, with the constant `(1+2d)^n (2π)^d` bound outside every quantifier.

## Mathematical role

This is Layer C's engine: `Limit.UnregClassOn`'s three size fields `hL2`, `hfin`, `hbound` all
follow from it.

**Why not the pointwise envelope.** `Physical/Envelope.lean`'s bound
`⟨k,ξ⟩^{2N}‖physCoeff u‖ ≤ C·(L¹ norms)` is not affordable at the order the class fields need:
its `L²` consequence requires `2N > σ + d`, so at `σ = 5d + 6` it asks for `6d + 7` derivatives
where `Limit.physClassFloorK d = 5d + 6` is what the class supplies.

**Why the Plancherel route costs exactly `σ`.** The weight enters *squared*:
`(⟨k,ξ⟩^σ)² = ⟨k,ξ⟩^{2σ}`, and `Limit.mixedBracket_pow_le_sum_coord_pow` splits `⟨k,ξ⟩^{2n}` into
the `2d + 1` pure coordinate powers, each of which *factors* as the square of one multiplier at
order `n`. So `n = σ` and the derivatives are of order `σ`, not `2σ`. That is the whole reason
the mixed Plancherel bridge was worth building.

Only pure one-directional derivatives appear; no mixed multi-index and no multinomial expansion.

## Interval and regime

Every `d`, every `n : ℕ` and every real `σ ≤ n` (no lower bound on `σ` is used: the bracket is at
least `1`); `u` and its `2d` pure derivatives of order `n` in `PhysL2Data`, with the two
multiplier identities at order `n`.

## Downstream users

The Layer C size fields of `_formalization/r10_physical_uniqueness.blueprint.md`
(items 19.21–19.23).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
