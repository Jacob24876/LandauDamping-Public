---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/PairLicense.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.PairLicense
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - summability
  - sobolev-embedding
  - shear
---

# The ten `ShearSummable` licences, derived from `Limit.UnregClass`

## Main definitions

- `UnregProfileSolution.reindex` — a solution transports along any change of parameter bundle, `P` being a phantom parameter of the structure.

## Main theorems

- `UnregClass.norm_moment_le` — **the uniform pointwise envelope** of a class member's retained moments: `‖â_β(t,k,η)‖ ≤ C_sup(d,q,0,0,q₀)·M` on `|β| + q ≤ ⌊m⌋`, `d < 2q`, `t ∈ [0,T]`.
- `norm_diff_moment_le` — the same for the difference of two class members, doubled, by the triangle inequality.
- `UnregClass.envBound_moment` — the **weighted** form, `⟨k,η⟩^{q₀}·‖â_β(t,k,η)‖ ≤ C_sup·M`, i.e. `Limit.EnvBound q₀ (C_sup·M)` written out.
- `envBound_diff_moment` — its difference form.
- `UnregClass.summable_bareFieldCoeff`, `summable_bareFieldCoeff_diff` — the `ℓ¹` lattice mass of the bare field and of the difference field, from class data.
- `cancelLicense_h1_of_class`, `cancelLicense_h2_of_class` — two of `Limit.CancelLicense`'s nine slots, derived at the pair.
- `UnregProfileSolution.reindex_a`, `UnregProfileSolution.reindex_f0` — the re-index's two projections.
- `unregDiffLicense_of_class` — **`MATH-P15a-uniqueness-assembly` residual (a), the `ShearSummable` half**: the ten `Limit.ShearSummable` fields of `Limit.UnregDiffLicense` constructed from two class memberships, with `Limit.CancelLicense` the only remaining hypothesis.

## Mathematical role

`MATH-P15a-uniqueness-assembly` residual (a) records that `Limit.UnregDiffLicense`'s ten
`Limit.ShearSummable` fields and its `Limit.CancelLicense` are *hypotheses, not consequences*, and
prices deriving them at 400–600 lines of fibre-`L²` bounds, a Cauchy–Schwarz in `η` and a weighted
`ℓ¹` mode sum. Its 2026-08-28 amendment adds that this route "was **not** the route that worked"
even at `ε > 0`, and prescribes the fix: *"price one extra order of decay into the class's size
data before starting"*.

**That order was already paid, by P19.** The class carries its `L²` and size data at the
intermediate order `p_mid = q₀ + d + 1` (`Limit.pmidOf`), which is `d + 1` orders above the order
`q₀` the estimates consume — and `d + 1` is exactly the Cauchy–Schwarz order the Sobolev sup
embedding spends (`Limit.s3RegX_flat_of_fibre_L2`, `Limit.pmidOf_sub_succ`). So `Limit.UnregClass`
*does* supply a `(k,η)`-uniform pointwise envelope of every retained moment, and not merely the
integrated control the register entry attributes to an `X_low` class. That is
`UnregClass.norm_moment_le`, and once it is in hand the ten summability licences are not analysis at
all — they are `Limit.shearSummable_of_shift_bound` applied ten times, because the streaming symbol
is `l`-independent after the shift and the field's `ℓ¹` lattice mass is the landed
`Limit.bareField_modeSums`. The three `∇_v f̂⁰` slots need even less: the equilibrium is
homogeneous, so their lattice sum has one term.

The three groups, and what each costs:

* the three `∇_v f̂⁰` slots (`hgradU`, `hgradU'`, `hgradDiff`) are free from the equilibrium's
  homogeneity;
* the five `𝒟ₜ` slots (`hmomUU`, `hmomU'U`, `hmomU'U'`, `hmomDiff`, `hmomTail`) and the top-order
  transport slot `hmomTop` are the shear criterion at the class envelope, with the streaming symbol
  moved to the outer frequency by `Nonlinear.dtSymbol_shift`;
* the lower-moment remainder `hmomLow` is the criterion with no symbol at all.

## Compatibility notes

**The trace budget shortens the moment range, and that is the one genuine cost.**
`FieldTrace.fiber_sup_le_moment_sum_on` buys a pointwise value at `β` with the `L²` fibres of the
whole block `β + γ`, `|γ| ≤ q`, and it needs `d < 2q`. So the envelope exists on
`|β| + q ≤ ⌊m⌋`, **not** on the full retained range — the same shortening
`MATH-R9-limit-class-membership` records for the `ε` limit, and it is paid the same way: the
licences are produced at the reduced bundle `Limit.momentOrderParameters P n hn`, whose retained
range is `|α| ≤ n` (`Limit.floor_momentOrderParameters_m`). Since
`Limit.hkm_profileReconstruction_eq` reads the uniqueness conclusion at `α = 0` only, a reduced
moment range costs nothing physically.

## Interval and regime

The horizon `[0, T]`, every reduced multi-index `|α| ≤ n` with `n + q ≤ ⌊P.m⌋` and `d < 2q`, every
lattice mode, every velocity frequency, every component. The envelope constant
`C_sup(d,q,0,0,q₀)·M` is bound outside every quantifier over `t`, `β`, `k`, `η`.

## Downstream users

None yet in Lean: `Limit.hkm_uniqueness_pointwise` still takes a full `Limit.UnregDiffLicense`,
whose `hcancel` field this module does not construct.

## Deferred tasks

Recorded on `MATH-P15a-uniqueness-assembly`, and stated here so the page is honest about what R9
still owes.

* **`Limit.CancelLicense`'s remaining seven slots.** `h1` and `h2` are derived here; `hmeas`,
  `hint`, `habs`, `hIA`, `hIC`, `hSC` and `hcommmeas` are not. They are measure-theoretic rather
  than summability-theoretic, and `hcommmeas` additionally needs the `MATH-coeffmeasure-fibrewise`
  bridge at `Limit.commCoeff`.
* **Residual (b) does not follow from this envelope, and the shortfall is exactly `d`.** The energy
  majorant needs an integrable pointwise bound on `⟨k,η⟩^{2q₀}·‖h‖·‖F‖` uniformly in the time
  parameter; with both slots enveloped at order `p` that is `⟨k,η⟩^{2q₀−2p}`, integrable on
  `count ⊗ volume` only for `2p − 2q₀ > d`. This module's envelope has `p = q₀`, so the exponent is
  `0`. Raising it would need the class's `L²` datum at `p_mid + (d+1)` rather than at `p_mid`, or
  the `S3` bundle at a higher weight at a **non-zero** base index — the class carries `hS3mid` only
  at `β = 0`.
* **The `ε` limit's Gevrey data cannot fill that gap**, because the residuals are *pair-level*: in
  `Limit.hkm_uniqueness_pointwise` only one of the two solutions can be the `ε` limit, and every
  slot this module leaves open reads either the other solution's field or the difference.
