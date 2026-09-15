---
module_path: LandauDamping/Limit/EquilibriumBridge/GaussianSchwartz.lean
import_path: LandauDamping.Limit.EquilibriumBridge.GaussianSchwartz
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - inhabitation
  - fourier
---

# A genuine `SchwartzMap` through `SchwartzDatum.lean`'s interface

## Main definitions

- `gaussianWitnessWidth` — the single heat-kernel width `tau = 1/(8 pi^2)`, the one time at which AnalysisBase's `GaussianSchwartz.velocityGaussianSchwartz tau` Fourier-transforms, in Mathlib's `e^{-2 pi i <v,w>}` normalization, exactly onto the landed profile `Volterra.Resolvent.witnessGaussian d eta = e^{-||eta||^2/2}`.
- `physicalGaussian` — the physical equilibrium as a genuine element of Mathlib's Schwartz space, `(2 pi)^{d/2} e^{-2 pi^2 ||v||^2}`.
- `physicalGaussianWitness` — that Schwartz map scaled by a real constant `c`; the scale is cleanLD's smallness knob, carried on the PHYSICAL function rather than on the moment family.
- `schwartzGaussianScale` — the two-radius smallness scale `bridgeDelta0 d q lam C_W / (1 + physicalMomentSum (q+1) lam0 (gaussianMomentFamily d))`: the threshold read at the DELIVERED radius `lam`, the moment sum at cleanLD's `lam0`.

## Main theorems

- `gaussianWitnessWidth_pos` — the width is strictly positive.
- `physicalGaussian_apply` — the closed form `(2 pi)^{d/2} e^{-2 pi^2 ||v||^2}`, from AnalysisBase's heat-kernel normalization `(4 pi tau)^{-d/2} e^{-||v||^2/(4 tau)}` at `tau = 1/(8 pi^2)`.
- `fourier_const_mul` — a complex constant passes through Mathlib's Fourier integral (`VectorFourier.fourierIntegral_const_smul` at the `EuclideanSpace` instance).
- `fourier_physicalGaussian` — **the normalization, proved**: `𝓕 (physicalGaussian d) = witnessGaussian d`, with NO residual constant, because Mathlib's `(pi/b)^{d/2}` at `b = 2 pi^2` is `(2 pi)^{-d/2}` and cancels the heat-kernel prefactor.
- `physicalGaussianWitness_apply` — the scaled witness evaluates to `c` times `physicalGaussian d`.
- `schwartzProfile_physicalGaussianWitness` — **Checkpoint 1**: the `SchwartzDatum.lean` profile of the physical witness in closed form, `schwartzProfile (physicalGaussianWitness d c) = c . witnessGaussianX d`.
- `momentFamilyOfProfile_const_mul` — a complex constant passes through `Limit.momentFamilyOfProfile`, fibre by fibre.
- `analyticMomentFamilyOfSchwartz_physicalGaussianWitness` — **the two developments meet**: the family `SchwartzDatum.lean` builds from the physical Schwartz witness IS `SmallGaussian.lean`'s `scaledGaussianMomentFamily d c`, so every bound proved there transports with no re-derivation.
- `analyticProfileL2_witnessGaussianX` — cleanLD's displayed `L^2` finiteness for the Gaussian profile itself, at every order and every radius `0 <= lam0`; the chart-side form of the landed `Limit.integrable_analyticWeight_sq_gaussianMomentFamily`, transported along the measure-preserving re-norming.
- `analyticProfileL2_const_mul` — `Limit.AnalyticProfileL2` is closed under multiplication by a complex constant (the integrand picks up `||c||^2`).
- `analyticProfileL2_schwartzProfile_physicalGaussianWitness` — **`hfin` for the physical witness**, at every order, every scale, every radius `0 <= lam0`.
- `schwartzGaussianScale_pos` — the two-radius scale is strictly positive, from `Limit.bridgeDelta0_pos`.
- `physicalMomentSum_physicalGaussianWitness_le` — **`hmom` for the physical witness**: at that scale the moment sum read at `lam0` is below cleanLD's threshold read at `lam`. Degree-one homogeneity (`Limit.physicalMomentSum_scaledGaussian`) is the only ingredient.
- `physicalGaussianWitness_ne_zero` — the witness is not the zero Schwartz function: its value at `v = 0` is `c (2 pi)^{d/2}`.
- `nonempty_equilibriumClass_at_schwartz_gaussian` — **the module deliverable, Checkpoint 2**: there is a physical equilibrium `f^0 : 𝓢(R^d_v, C)`, concretely `c (2 pi)^{d/2} e^{-2 pi^2 ||v||^2}`, which is nonzero, whose velocity-moment family has nonzero zeroth moment, and which satisfies the ENTIRE hypothesis list of `Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` — `hfin`, `hmom` and `hdelta0` all discharged, no hypothesis on `f^0` left.

## Mathematical role

`EquilibriumBridge/SchwartzDatum.lean` retypes `thm:MV`'s equilibrium hypothesis over a physical
Schwartz `f^0`, and `Parameters/PublicBridge.lean` consumes that interface — but until this module
no `SchwartzMap` TERM had ever been fed through it. `EquilibriumBridge/SmallGaussian.lean` does
exhibit a nondegenerate equilibrium class, yet directly at the Fourier-moment level, at the
coefficient family `Limit.gaussianMomentFamily`, never through a physical-space Schwartz function.
This module connects the two, so the Schwartz-typed interface is now known to be non-vacuous at a
concretely exhibited, nonzero physical equilibrium.

### The Fourier normalization, pinned

Mathlib's `𝓕 g(w) = int e^{-2 pi i <v,w>} g(v) dv`, so a Gaussian is NOT self-dual at width 1:
`fourier_gaussian_innerProductSpace` gives `𝓕 (e^{-b||.||^2})(w) = (pi/b)^{d/2} e^{-pi^2||w||^2/b}`.
The landed profile `e^{-||eta||^2/2}` forces `pi^2/b = 1/2`, i.e. `b = 2 pi^2`, and then the
prefactor is `(2 pi)^{-d/2}`. Multiplying it away gives `(2 pi)^{d/2} e^{-2 pi^2 ||v||^2}`, which is
AnalysisBase's `GaussianSchwartz.velocityGaussianSchwartz` at `tau = 1/(8 pi^2)` — its own
heat-kernel normalization `(4 pi tau)^{-d/2}` IS `(2 pi)^{d/2}` there. The identity is the sharp
form of "a probability density has `𝓕(0) = 1`".

### Why `smallGaussianScale` could not be reused verbatim

`Limit.smallGaussianScale` divides `bridgeDelta0 d q lam0 C_W` by `1 + physicalMomentSum ... lam0 ...`
at a SINGLE radius, which is right when the datum is delivered at the radius at which the moment
bound is read. Through `Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` the two radii differ —
the moment sum is read at cleanLD's `lam0`, the class delivered at `lam < lam0` — and `bridgeDelta0`
is not monotone in its radius argument (it carries `Csup d q lam 1 0` and `e^{lam}` in the
denominator against `lam^2` in the numerator). `schwartzGaussianScale` is the two-radius scale; its
proof is `Limit.physicalMomentSum_scaledGaussian` verbatim, not a new estimate.

## Downstream users

None yet: like `PhysicalDatum.lean` and `SmallGaussian.lean` this is a fidelity statement, and its
consumers are the register and the R3 module pages. `Parameters/PublicBridge.lean` is deliberately
NOT changed — it correctly takes `f^0` as a hypothesis, matching `thm:MV`'s own universal
quantification over the equilibrium; this module shows that hypothesis set is non-vacuously
satisfiable, as a separate fact.

## Compatibility notes

Every hypothesis is cleanLD's own: `d < 2q` is `M_0 > d/2 + 1` at `M_0 = q+1`; `0 < lam < lam0` and
`P.lam1 < lam` are `thm:MV`'s opening `lam0 > lam1 > lam2 > 0` with the delivered radius one rung
inside `lam0` (the margin `SchwartzDatum.lean` spends in `hreg`'s `L^1` leg, recorded as necessary
on `MATH-R3-hreg-radius-margin`); `C_W` needs no sign hypothesis, because `bridgeDelta0` divides by
`1 + |C_W|`. Every dimension `d`, including `d = 0`.

The Schwartz-space packaging of the Gaussian is AnalysisBase's
(`AnalysisBase/HarmonicAnalysis/GaussianSchwartz.lean`), not Mathlib's — Mathlib has no
`SchwartzMap`-valued Gaussian.

## Deferred tasks

- No `alignment:` rows: an inhabitation witness formalizing no labelled statement, in the
  convention `Limit.equilibriumClass_gaussian`, `Limit.nonempty_equilibriumClass_nondegenerate` and
  `Limit.unregProfileSolution_zero` already use. The source label for what the witness unblocks
  stays on the `thm:MV` row of `landaudamping_limit_equilibriumbridge.md`.
- `fourier_const_mul` mentions no Landau-damping object at all — it is pure Mathlib plumbing over
  `VectorFourier.fourierIntegral_const_smul` at the `EuclideanSpace` instance, and is
  `AnalysisBase` harmonic-analysis material. Recorded on `PROM-R3-equilibrium-bridge-general`
  with the siblings from `PhysicalDatum.lean`, `SmallGaussian.lean` and `SchwartzMoments.lean`,
  and kept in the paper layer for the reason that entry gives (this packet, too, ran alongside
  several others in the same tree). `analyticProfileL2_const_mul` and
  `momentFamilyOfProfile_const_mul` are NOT in that batch: both mention repo-specific objects
  (`Limit.AnalyticProfileL2`, `Limit.momentFamilyOfProfile`) and belong exactly where they are.
- What this module does NOT do is change `Parameters/PublicBridge.lean`'s own quantifier: that page
  stays as it is, and its `partial` rows are unchanged by this packet. What is new is that the
  hypothesis set it carries is now known to be satisfiable at a genuine `SchwartzMap`.
