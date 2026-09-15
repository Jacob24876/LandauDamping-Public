---
module_path: LandauDamping/Limit/BareCancel/Dominated.lean
import_path: LandauDamping.Limit.BareCancel.Dominated
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - integrability
  - summability
---

# A lattice family dominated by `Λ(ℓ)·c·⟨k,η⟩^{−2ρ}`

## Main theorems

- `summable_of_latticeDominated` — the lattice series converges absolutely at each velocity frequency.
- `norm_tsum_le_latticeDominated` — the lattice sum inherits the majorant, with the total mass `∑_ℓ Λ(ℓ)` in place of `Λ(ℓ)`.
- `integrable_of_latticeDominated` — each row is Bochner integrable in `η`.
- `tsum_lintegral_enorm_ne_top_of_latticeDominated` — **`hint` in the abstract**: the row masses are jointly finite.
- `integrable_tsum_of_latticeDominated` — **`hIA`/`hIC` in the abstract**: the summed family is integrable.

## Mathematical role

`Limit/BareCancel/Majorant.lean` proves that both integrands of `eq:P15a-exact-cancel` obey the
same pointwise majorant `‖F_ℓ(η)‖ ≤ Λ(ℓ)·c·⟨k,η⟩^{−2ρ}`, with `Λ` summable on the lattice and
`d < ρ`. Every one of the seven measure-theoretic slots of `Limit.CancelLicense` is one integration
or one summation of that inequality, and **none of them looks at what `F` is**. So the analysis is
collected here once, for an abstract family, and `Limit/BareCancel/License.lean` spends it twice.

`Limit.integrable_mixedBracket_rpow_neg` and `Limit.summable_integral_mixedBracket_rpow_neg` are
the two facts about `⟨k,η⟩^{−2ρ}` used, and both hold exactly for `d < ρ`. That single threshold is
therefore the whole arithmetic content of the unregularized derivation.

## Compatibility notes

**Mathlib carries no `integrable_tsum` at this version.** The `tsum`'s a.e.-strong measurability is
therefore built from its partial sums, by `MeasureTheory.aestronglyMeasurable_of_tendsto_ae` along
`Filter.atTop` on `Finset (LatticeVec d)` — exactly the route `Limit.aestronglyMeasurable_shearDot`
takes, and legitimate because the lattice is countable. The finite-integral half is the majorant
again.

## Interval and regime

No time, no solution, no field: every statement is about an arbitrary summable nonnegative lattice
profile `Λ`, an arbitrary nonnegative constant `c`, an arbitrary frozen lattice mode `k` and every
velocity frequency. `ρ` is above the threshold `d` wherever an integral is taken and unconstrained
where only a sum is.

## Downstream users

`Limit/BareCancel/License.lean`.
