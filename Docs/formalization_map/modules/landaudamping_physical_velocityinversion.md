---
module_path: LandauDamping/Physical/VelocityInversion.lean
import_path: LandauDamping.Physical.VelocityInversion
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - fourier-inversion
  - physical-uniqueness
  - promotion-candidate
---

# The velocity analysis map, and the second order of the velocity inversion

## Main definitions

- `velocityAnalysis` — the unnormalized forward velocity transform `(𝒜 g)(ξ) = ∫ g(v)e^{−i⟪ξ,v⟫}dv`
  of this repository's `2π`-free convention; exactly the integrand of the landed
  `Limit.integral_velocitySynthesis_mul_conjMode`, given a name so that both orders of the
  inversion can be stated as composites.

## Main theorems

- `velocityAnalysis_def`, `velocityMode_neg_eq` — unfolding, and the character at a negated
  frequency.
- `velocityAnalysis_eq` — **the reflection identity** `(𝒜 g)(ξ) = (2π)^d·(𝒮 g)(−ξ)`.
  Unconditional: the two integrands are the same function of the integration variable, the real
  inner product being symmetric, so it holds at the Bochner integral's junk value too.
- `integrable_velocityAnalysis_iff` — `𝒜 g` is integrable exactly when `𝒮 g` is; this is why the
  second order of the inversion carries **no** hypothesis the landed one does not.
- `velocityAnalysis_velocitySynthesis` — the landed inversion `𝒜(𝒮 g) = g`, in the analysis-map
  spelling.
- `velocitySynthesis_velocityAnalysis` — **the second order**, `𝒮(𝒜 g) = g`, for `g` continuous
  and integrable with integrable synthesis.

## Mathematical role

`Limit/EpsilonLimit/PhysicalPDE/Inversion.lean` lands the *synthesis-direction* half of the
velocity Fourier inversion, which is all the R8 reconstruction needed: it starts from a coefficient
field and produces a function. The physical-competitor transfer of
`_formalization/r10_physical_uniqueness.blueprint.md` runs the other way — it reads a coefficient
field off an arbitrary classical solution — and therefore needs `𝒮(𝒜 g) = g`, the order the
landed lemma does not supply.

The two orders differ by the reflection `ξ ↦ −ξ` and nothing else, so this module proves the second
one from the first by a single measure-preserving change of variables
(`MeasureTheory.integral_neg_eq_self`, Lebesgue measure on a normed space being neg-invariant)
rather than by a second appeal to Mathlib's inversion theorem. Consequently nothing here can drift
from the landed convention: if `velocitySynthesisNormalization` or `velocityMode` were changed, both
orders would move together.

## Downstream users

The analysis map `Limit.physCoeff` of the physical-competitor transfer, whose velocity leg is
`velocityAnalysis` and whose inverse relationship to `Limit.profileReconstruction` is
`velocitySynthesis_velocityAnalysis` read fibre by fibre.

## Compatibility notes

Nothing in this module mentions Vlasov, Landau damping, a potential, an equilibrium or a Gevrey
radius: it is generic harmonic analysis on `EuclideanSpace ℝ (Fin d)` and is a promotion candidate
to `AnalysisBase` alongside `LandauDamping/Physical/MomentSobolev.lean`. It is deliberately **not**
in `PROM-R10-phys-hkell`'s scope — that entry is about the physical moment-weighted Sobolev class,
and mixing two independent promotions into one cross-repo batch is the failure
`_formalization/run_acceleration.md` §1.3 records.
