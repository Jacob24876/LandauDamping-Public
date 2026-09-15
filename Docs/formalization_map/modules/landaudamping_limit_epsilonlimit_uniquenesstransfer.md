---
module_path: LandauDamping/Limit/EpsilonLimit/UniquenessTransfer.lean
import_path: LandauDamping.Limit.EpsilonLimit.UniquenessTransfer
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - uniqueness
  - epsilon-limit
  - classical-reconstruction
  - almost-everywhere
---

# Transferring coefficient-level uniqueness to the classical solution

## Main theorems

- `EpsilonLimitSetup.limitCoeffRep_eq_of_ae_eq` — **the a.e.-to-everywhere upgrade at the object R9 wants it for**: two `ε`-limits whose `α = 0` representatives agree `coeffMeasure d d`-a.e. at a common horizon time agree at every frequency. Both fibres are continuous in the velocity frequency (`EpsilonLimitSetup.continuous_limitCoeffRep_freq`), so `Limit.eq_of_ae_eq_coeffMeasure_of_continuous_fibre` applies.
- `EpsilonLimitSetup.classicalReconstruction_eq_of_limitCoeffRep_eq` — equal representatives give the same reconstructed profile at every `(x, v)`: `classicalReconstruction t` is `profileReconstruction (limitCoeffRep t)` by definition, so this is a congruence, not an estimate.
- `EpsilonLimitSetup.classicalReconstruction_eq_of_ae_eq` — the two composed, at the reconstructed profile.
- `EpsilonLimitEquationSetup.classicalSolution_eq_of_limitCoeffRep_eq` — **`F` is determined by the equilibrium and the `α = 0` representative**: `classicalSolution` is `(2π)^{d/2}` times the equilibrium's own inversion plus the free-transport pullback of the reconstructed profile.
- `EpsilonLimitEquationSetup.classicalSolution_eq_of_ae_eq` — **R9's items 2–3 composed at `cleanLD.tex`'s `F`**: two `ε`-limits with the same equilibrium whose `α = 0` representatives agree a.e. at a common horizon time have the same classical solution at every `(x, v)`.

## Mathematical role

`_formalization/main_theorem_repairs_handoff.md#R9` has three items. Its second ("two classical
solutions have the same coefficient solution") and third ("upgrade a.e. to everywhere via the
classical representatives' continuity") are what this module lands, in the only direction this
repository can currently supply them.

The point is that nothing on the physical side of R8 is an existence assertion: both
`EpsilonLimitSetup.classicalReconstruction` and `EpsilonLimitEquationSetup.classicalSolution` are
*exhibited* functions of the single coefficient field `EpsilonLimitSetup.limitCoeffRep t` (and, for
the second, of `f̂⁰`). So once two coefficient fields are known equal **pointwise**, physical-space
equality is a rewrite. All the content is in getting from a.e. to pointwise, and that is R8's own
continuity witness plus one measure-theoretic lemma.

Stated the other way round: **this module is the half of R9 that is not blocked.** It is ready to be
composed with a coefficient-level uniqueness theorem for the `ε`-limit the moment one exists.

## Downstream users

None yet. The intended consumer is R10's public assembly, which needs "there exists a *unique*
global classical solution"; that consumer additionally needs the coefficient-level uniqueness
hypothesis `hae`, which is not available (see below).

## Compatibility notes

The two setups need not share a horizon: each carries its own `t ∈ Set.Icc 0 T` membership. The
interval is the **closed** horizon, because that is where
`EpsilonLimitSetup.continuous_limitCoeffRep_freq` holds — unlike the limiting equation, which lives
on the open `(0, T)`.

## Deferred tasks

- **The converse direction — `MATH-R9-reconstruction-injectivity` — is now proved, and the entry is
  `closed` (2026-09-11).** `_formalization/r9_scoping.md` described "same `F`" and "same
  coefficients" as "two views of one already-built bijection (Fourier inversion)"; only the
  synthesis leg (`profileReconstruction`) existed when this page was written. The analysis leg is
  `Limit.physCoeff` (`LandauDamping/Physical/Analysis.lean`) and both composites are landed in
  `LandauDamping/Physical/Inversion.lean`: `Limit.profileReconstruction_physCoeff` recovers a
  physical function from its coefficients, and `Limit.physCoeff_profileReconstruction` recovers a
  `HasMixedGevreyDecay` coefficient field from the function it reconstructs — the injectivity the
  entry asked for. Two caveats travel with it and are recorded in the entry rather than here: the
  second composite carries `Integrable (velocitySynthesis (latticeProfile b z))`, which Gevrey
  decay does not supply (`MATH-R8-velocity-integrability`, the same hypothesis the landed
  `integral_pullbackReconstruction` carries), and the first is stated against explicit analytic
  facts rather than against `Limit.MemPhysHkEll`.
- **The hypothesis `hae` is not discharged anywhere.** Producing it for two solutions of the
  limiting equation with the same data is R9's other half, and it is blocked: see
  `MATH-R9-order-zero-gronwall` (the order-0-only Grönwall route is refuted, not merely unfinished)
  and `MATH-P15E-nonlinear-graph-identification` (the equation at every retained `α != 0`).
