---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/PairCancel.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.PairCancel
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - shear
  - sobolev-embedding
---

# `Limit.UnregDiffLicense` constructed, and the exact class-order enlargement it costs

## Main definitions

- `UnregClassAtOrder` — the three *order-dependent* fields of `Limit.UnregClass` (`hL2`, `hfin`, `hbound`) read at an arbitrary Sobolev order `σ`.

## Main theorems

- `UnregClass.atOrder_q0` — the class supplies its own order-`q₀` instance, which is the exact sense in which the enlargement below is "the same three fields, at a higher order".
- `UnregClassAtOrder.envBound_moment` — the uniform pointwise envelope `⟨k,η⟩^{σ}·‖â_β(t,k,η)‖ ≤ C_sup(d,q,0,0,σ)·M` at the data's own order.
- `envBound_diff_moment_atOrder` — the same for the difference of two members, doubled, symmetric in the pair.
- `cancelLicense_diff_of_class` — **`Limit.CancelLicense` at a pair of class members, derived**.
- `unregDiffLicense_of_class_atOrder` — **`Limit.UnregDiffLicense` constructed from class data alone**, with no remaining hypothesis.

## Mathematical role

`Limit.unregDiffLicense_of_class` derives the ten `Limit.ShearSummable` fields of
`Limit.UnregDiffLicense` from two class memberships and leaves exactly one hypothesis:
`Limit.CancelLicense` at the difference. `Limit/BareCancel/License.lean` now derives that too —
symmetrically, at the bare field, with no Gevrey and no `ε`-limit fact — from a decaying pointwise
envelope of the datum. This module supplies that envelope from class-shaped data and, in doing so,
measures the gap precisely.

`Limit.UnregClass` carries three order-dependent fields; `Limit.UnregClassAtOrder` is exactly those
three read at an arbitrary order `σ`. The class gives `UnregClassAtOrder … q₀` and nothing stronger,
because the Sobolev sup trace spends `d + 1` orders of the `L²` datum and `p_mid` is only `d + 1`
above `q₀`. `UnregClassAtOrder.envBound_moment` turns the predicate at order `σ` into the pointwise
envelope at order `σ`, for any member and at every retained moment. So the envelope the cancellation
licence needs is available exactly when the three fields hold at

    σ  =  2q₀ + 1 + 2ρ ,        ρ > d ,          e.g.  σ = 2q₀ + 2d + 3 ,

i.e. when the class's `hL2` sits at `pmidOf σ d = 2q₀ + 3d + 4` rather than at `p_mid = q₀ + d + 1`.

## Compatibility notes

**Why the enlargement is satisfiable, and where.** At the `ε` limit every polynomial-order `L²`,
finiteness and size datum is free, at **every** order simultaneously, by domination of the Gevrey
bound (`Limit/EpsilonLimit/HkmClass/MomentL2.lean` — `integrable_limitMomentRep_fibre_sq`,
`weightedCoeffSq_limitMomentRep_ne_top`, `sum_sobolevNormQ_limitMomentRep_le`, each quantified over
every `ρ ≥ 0`); and at the stationary zero-mode witness the three fields are *hypotheses on an
arbitrary datum* (`Limit.unregClass_of_zeroMode` takes `hbL2`/`hbfin`/`hbbound` as inputs), so
raising `σ` changes only what that datum must satisfy. So enlarging `σ`
narrows the class without emptying it. **That is the only place Gevrey is ever mentioned in this
chain, and it is on the membership side, never inside the uniqueness argument.**

**The moment range is the reduced one.** The Sobolev sup trace costs `q > d/2` velocity moments, so
the licences are produced at `Limit.momentOrderParameters P n hn` with `n + q ≤ ⌊P.m⌋`. Physically
free, since `Limit.hkm_profileReconstruction_eq` reads the conclusion at `α = 0`.

## Interval and regime

The horizon `Set.Icc 0 T` wherever a size bound is read, every real time where only regularity is;
every reduced multi-index `|α| ≤ n` with `n + q ≤ ⌊P.m⌋` and `d < 2q`; every lattice mode and every
velocity frequency. The envelope constant `C_sup(d,q,0,0,σ)·M` and its doubling for the difference
are bound outside every quantifier over `t`, `α`, `k`, `η`.

## Downstream users

None yet in Lean: `Limit.hkm_uniqueness_pointwise` takes a `Limit.UnregDiffLicense` **and** the
`henergy` energy identity, and only the first is constructed here.

## Deferred tasks

Recorded on `MATH-P15a-uniqueness-assembly` and `MATH-R9-limit-class-membership`.

* **`Limit.UnregClass` is not enlarged.** The two `Limit.UnregClassAtOrder` hypotheses are the exact
  enlargement, stated explicitly so that the number is visible and no landed structure is edited.
  Performing it would move `hL2`, `hfin` and `hbound` from `p_mid` to `σ = 2q₀ + 1 + 2ρ` and sweep
  every consumer, every producer (the zero-mode witness, `Limit.unreg_uniqueness_coulomb`) and the
  `ε`-limit membership construction.
* **Residual (b) is untouched**: `Limit.unreg_cauchy_stability`'s `henergy` slot still has no
  integrable dominating function, and building one needs an envelope of the right-hand side
  `Limit.unregDiffRhs` as well as of the difference.
* **Residual (c) is untouched**: the non-vacuity witness is still stationary.
* **The `ε` limit is not exhibited as a member.** It inhabits the horizon-indexed
  `Limit.UnregProfileSolutionOn`, not `Limit.UnregProfileSolution`, so an `UnregClassOn` re-index is
  still owed before any of this applies to the constructed solution.
