---
module_path: LandauDamping/Physical/EquilibriumClass.lean
import_path: LandauDamping.Physical.EquilibriumClass
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - hypothesis-class
  - function-spaces
  - velocity-moments
  - uniqueness
  - physical-side
  - schwartz
---

# The equilibrium lies in every physical class, so `f(t)` and `f(t) − f⁰` have the same one

## Main theorems

- `contDiff_velMonomial_snd` — the velocity monomial `v^α`, read on the product `Q_d × ℝ^d`, is
  `C^n` at **every** order `n`: it is a finite product of coordinate projections composed with
  `Prod.snd`, all continuous linear.
- `contDiff_physMoment` — taking a velocity moment therefore costs no regularity: `physMoment α u`
  is exactly as smooth as the joint function `(x, v) ↦ u x v`.
- `physMoment_add`, `physMoment_sub` — `v^α` distributes over sums and differences of profiles.
- `memPhysHkEll_congr` — class membership only sees the values of the profile.
- `memPhysHkEll_add`, `memPhysHkEll_sub` — **(E1)** the physical class `MemPhysHkEll K L` is closed
  under sums and differences, at every `K, L`. Proved through `iteratedFDeriv_add_apply` /
  `iteratedFDeriv_sub_apply`, whose `ContDiffAt` side conditions come from `contDiff_physMoment`.
- `memLp_two_iteratedFDeriv_schwartz` — every iterated derivative of a Schwartz function on `ℝ^d`
  is in `L²(volume)`: it is uniformly bounded (Schwartz seminorm at `k = 0`) *and* integrable
  (`SchwartzMap.integrable_pow_mul_iteratedFDeriv` at `k = 0`), so its square is dominated by a
  constant times itself.
- `memLp_comp_snd` — the position leg of `physProdMeasure d` is a **finite** measure (total mass
  `(2π)^d`), so `Measure.map Prod.snd` of the product is a finite multiple of velocity Lebesgue
  measure and `L²` in `v` alone upgrades to `L²` on `Q_d × ℝ^d`.
- `memLp_two_iteratedFDeriv_snd_schwartz` — every derivative of a position-constant Schwartz
  profile, read on the product, is in `L²(Q_d × ℝ^d)`. `Prod.snd` is continuous linear, so
  `ContinuousLinearMap.iteratedFDeriv_comp_right` turns the product-side derivative into the
  velocity-side one precomposed with `snd`; the norm bound `‖snd‖^j` then suffices, since `MemLp`
  needs a bound and not an identity.
- `physMoment_const_schwartz` — the velocity moment of a position-constant Schwartz profile is
  again a Schwartz map, namely `AnalysisBase`'s `CylinderFourier.velMulCLM α g`, read through
  `Prod.snd`.
- `memPhysHkEll_of_schwartz` — **(E2)** a Schwartz velocity profile, constant in position, lies in
  **every** `H^K_L(Q_d × ℝ^d)`. This is the substantive half of the module.
- `memPhysHkEll_sub_schwartz_iff` — **(E3)** subtracting a position-constant Schwartz velocity
  profile does not change membership in `H^K_L`.
- `physHkEllNorm_sub_le`, `physHkEllNorm_sub_schwartz_le` — the matching triangle inequality for
  the source's displayed finite quantity `physHkEllNorm`, with class hypotheses on the legs.

## Mathematical role

`cleanLD.tex`'s `thm:MV` asserts uniqueness *"among those taking values continuously in
`H^k_ℓ(𝕋^d × ℝ^d)`"* — the class hypothesis is on the **solution** `f(t, ·, ·)` itself. Every
analysis layer of `_formalization/r10_physical_uniqueness.blueprint.md` instead works with the
**perturbation** `F'(t) − f⁰`, because that is the object carrying a free-transport profile. If
the public Lean theorem simply imposed the class on the perturbation, it would be weaker than the
source on an extra, unrecorded count — a hypothesis the source does not make, in a place no
`alignment:` row would show it.

`memPhysHkEll_sub_schwartz_iff` is exactly the statement that removes that count, and it is **the
reason the public uniqueness hypothesis may be written on `f(t)` — the source's spelling — rather
than on the perturbation `f(t) − f⁰`.** The equilibrium `f⁰` is Schwartz in `v` and constant in
`x`, so it lies in every `H^K_L` of the box times `ℝ^d` (`memPhysHkEll_of_schwartz`); the class is
a linear condition (`memPhysHkEll_add`, `memPhysHkEll_sub`); hence the two spellings of the
hypothesis are *equivalent*, not merely comparable, and the public theorem may quote the source
verbatim while every analysis layer keeps working with the perturbation.

The norm comparison plays the same role one level up. The source's class asks for **continuity of
the `H^k_ℓ` norm in `t`**, so the analysis layers must move that clause between the two spellings
as well; `physHkEllNorm_sub_le` is the triangle inequality that does it, with the equilibrium leg
supplied for free by `memPhysHkEll_of_schwartz`.

## Interval and regime

Every dimension `d`, every pair of orders `K, L : ℕ` — no admissibility floor is imposed here —
on the box `Q_d = (0, 2π]^d` times the full velocity space `ℝ^d`, with reference measure
`physProdMeasure d`. `contDiff_velMonomial_snd` and `contDiff_physMoment` hold at every smoothness
order `n : WithTop ℕ∞`, including `⊤`. Nothing in this module mentions the Vlasov equation, a
field, or Landau damping.

## Downstream users

The public assembly of `_formalization/r10_physical_uniqueness.blueprint.md`: it is
`memPhysHkEll_sub_schwartz_iff` that lets the public statement's class hypothesis be written on
`f(t)`, and `physHkEllNorm_sub_schwartz_le` that transports the time-continuity clause of the
source's class between the solution and the perturbation.

## Compatibility notes

- The module's only repo dependency is `LandauDamping/Physical/MomentSobolev.lean`, which already
  pulls `AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FtEquiv`. The Schwartz-side
  work is done through that file's `CylinderFourier.velMulCLM` (multiplication by `v^α` as a
  continuous linear operator on `𝓢`) rather than by rebuilding the operator here — `velMulCLM_apply`
  is the single bridge, and `physMoment_const_schwartz` is its only use.
- `attribute [local instance 101] secondCountableTopologyEither_of_left` is set at the top of the
  file, the same local priority bump Mathlib's own Schwartz-space measure theory uses. Without it
  the `SecondCountableTopologyEither` side condition on `AEStronglyMeasurable` over the product
  `X d × ℝ^d` exhausts the typeclass heartbeat budget and the file fails to elaborate — the failure
  reads as a missing instance, not as a timeout, so it is recorded here.
- `physHkEllNorm_sub_le` and `physHkEllNorm_sub_schwartz_le` **carry class hypotheses that the
  blueprint's displayed signatures did not**. This is not a weakening: `physHkEllNorm` is a sum of
  `ENNReal.toReal`s, which is the junk value `0` at an infinite `eLpNorm`, so without
  `MemPhysHkEll` the `toReal` bookkeeping (`ENNReal.toReal_add`, `ENNReal.toReal_mono`) is
  unavailable and the inequality would be vacuous rather than informative. `MomentSobolev.lean`'s
  `eLpNorm_le_physHkEllNorm` records the identical trap. The equilibrium leg needs no hypothesis,
  since `memPhysHkEll_of_schwartz` supplies it.
- No source `label:` applies to these declarations — they are structural helpers for the class
  `MemPhysHkEll` defined in `MomentSobolev.lean`, whose own `alignment:` row against `thm:MV`
  already carries the fidelity record. Hence no `alignment:` block on this page.

## Deferred tasks

- `PROM-R10-phys-hkell` covers this module too: like `MomentSobolev.lean`, nothing here mentions
  Vlasov, a plasma or Landau damping — it is the statement that a Schwartz profile constant in one
  factor lies in a moment-weighted Sobolev class on a finite-measure factor times a Euclidean one,
  plus the linearity of that class. It is deliberately **not** promoted in this packet, on the same
  reasoning: promote the interface the physical layers settle on, not the guessed one.
