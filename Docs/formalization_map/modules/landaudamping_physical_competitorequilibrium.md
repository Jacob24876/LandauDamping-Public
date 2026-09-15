---
module_path: LandauDamping/Physical/CompetitorEquilibrium.lean
import_path: LandauDamping.Physical.CompetitorEquilibrium
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - schwartz
  - fourier-normalization
  - physical-side
  - uniqueness
  - r10
---

# The competitor's equilibrium **is** the machinery's, at the dilated Schwartz datum

## Main definitions

- `physCompetitorFamily` -- the physical competitor's velocity-moment family,
  `nu_d * (-1)^{|alpha|} * physMomentCoeff u alpha k eta`. Both convention scalars the coefficient
  machinery demands are carried **here** rather than inside `Limit.physMomentCoeff`, so that the
  landed `Limit.profileReconstruction_physCoeff` is untouched. This is factor (1) of
  `MATH-R10-competitor-coefficient-convention` executed the way the register's own note directs.

## Main theorems

- `boxCoeff_const_aux` (private) -- a constant **is** a single lattice mode: `fourierMode 0` is the
  constant `nu_d`, so `c = (nu_d^-1 c) * fourierMode 0`. The only observation the next two need.
- `boxCoeff_const_zero`, `boxCoeff_const_of_ne` -- the box coefficient of a constant: `nu_d^-1` times
  the constant at the zero mode, and zero at every other mode. A constant is the single mode
  `(nu_d^-1 c) * fourierMode 0`, so `Limit.boxCoeff_fourierMode` finishes.
- `physCoeff_const_position_zero`, `physCoeff_const_position_of_ne` -- the analysis map of a
  position-independent profile is spatially homogeneous, and at the zero mode is `nu_d^-1` times this
  repository's own `Limit.velocityAnalysis`.
- `coordMonomial_eq_velMonomial` -- `Limit.coordMonomial` and `CylinderFourier.velMonomial` are the
  same function, so the two developments' spellings of `v^alpha` interchange.
- `physMomentCoeff_const_position_zero`, `physMomentCoeff_const_position_of_ne` -- the same two
  statements at the integrand `v^alpha * g`.
- `coordMonomial_smul` -- the monomial rescales by `c^{|alpha|}` under a dilation of its argument.
- `coordMonomial_mul_velocityDilate` -- multiplying by `v^alpha` commutes with the dilation up to
  `(2pi)^{|alpha|}`. This is the whole of the `(2pi)^{|alpha|}` that
  `Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment` records against Mathlib's transform:
  read at a dilate it cancels.
- `fourier_coordMonomial_mul_velocityDilate` -- the transform of the dilated moment is
  `(2pi)^{-|alpha|}` times `Limit.velocityAnalysis` of the undilated moment.
- `analyticMomentFamilyOfSchwartz_velocityDilate_eq_physMomentCoeff` -- **the capstone**. The
  machinery's equilibrium family at the dilate, in the competitor's own vocabulary:
  `analyticMomentFamilyOfSchwartz (D f0) alpha k eta = (-1)^{|alpha|} * nu_d *
  physMomentCoeff (fun _ => f0) alpha k eta`. Every convention factor is on the right and there is
  no `2pi` among them -- the dilation has already cancelled it.
- `physCompetitorFamily_apply`, `physCompetitorFamily_zero` -- the two scalars displayed, and the
  zeroth moment where only `nu_d` survives (the moment Layer D's field bridge reads).
- `physCompetitorFamily_schwartz` -- **the headline**. The competitor's family of the LITERAL
  equilibrium `f0` -- the very function `Limit.physProfile` subtracts -- **is**
  `Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0)`, on the nose: no sign, no `2pi`,
  no normalization left over.
- `isVelocityMomentFamily_physCompetitorFamily_schwartz`, `isVelocityMomentFamilyOn_physCompetitorFamily_schwartz` -- **an independent check that the sign
  is the right one**: the naming convention `d_eta^alpha (a 0) = i^{|alpha|} a alpha` holds for the
  competitor's family of the equilibrium, proved by transporting the landed
  `Limit.isVelocityMomentFamily_schwartz` across the headline rather than by redoing any
  differentiation under the integral. The check therefore comes from a theorem that knows nothing
  about `Limit.physCoeff`.
- `physProfile_eq_sub_equilibriumSummand` -- the physical-space companion: what `Limit.physProfile`
  subtracts is exactly the equilibrium summand of the public assembly theorems' initial-trace
  clause, read at the dilate.

## Mathematical role

`Limit.PhysicalCompetitor` and `Limit.physProfile` state the competitor the source's way: the
literal `f0(v)` is subtracted. The coefficient machinery carries its equilibrium as a
velocity-moment family, and `MATH-R10-competitor-coefficient-convention` recorded that
`Limit.analyticMomentFamilyOfSchwartz f0` is not the family of that literal `f0` -- two scalars
separate them, a sign `(-1)^{|alpha|}` and a `2pi` dilation of the velocity frequency, the second
being the substantive one (the equation `Limit.UnregProfileSolutionOn.heqn` pairs the competitor's
family and the equilibrium family at the *same* `eta`).

This module closes both, exactly. The `2pi` goes into `Limit.velocityDilate`, whose surjectivity
onto the Schwartz space makes the reading a relabelling of the equilibrium binder rather than a
restriction of the class covered; the sign goes into `physCompetitorFamily`, competitor-side, which
is what the register's own note directs so that `Limit.profileReconstruction_physCoeff` does not
silently change. What is left is the headline identity, with no residual constant at all.

The convention Layer D should read off is the two legs in one convention:

    V.a t alpha = physCompetitorFamily (fun z v => F(t, z + t*v, v) - f0 v) alpha ,
    V.f0        = physCompetitorFamily (fun _ => f0) = analyticMomentFamilyOfSchwartz (D f0) .

The `nu_d = fourierModeNormalization d` common to both is forced, not chosen: `Limit.physCoeff` is
normalized so that `profileReconstruction (physCoeff u) = u`, while every machinery field satisfies
`nu_d^-1 * profileReconstruction b = (the physical function)` -- which is the `nu_d^-1` that
`Limit.EpsilonLimitEquationSetup.classicalSolution` divides out.

## Compatibility notes

`Limit.fourier_const_mul` is imported from `Limit/EquilibriumBridge/GaussianSchwartz.lean`, where
it was first needed, rather than restated here -- the duplicate-declaration gate of
`formalization_index.py check` is what caught the second copy.

**Purely additive on the Lean side.** No landed declaration changes -- in particular
`Limit.PhysicalCompetitor` keeps every field verbatim, `Limit.physProfile` keeps its definition,
and `Limit.physMomentCoeff` keeps its (unsigned, unnormalized) one. The docstrings of
`Physical/Competitor.lean` and `Physical/Profile.lean` gained a section pointing at the two
identities above; no statement in either file moved.

## Deferred tasks

- `MATH-R10-competitor-field-mode-normalization` -- the *field* leg of the same `nu_d` bookkeeping,
  **now CLOSED** (2026-09-11) and closed on the definition's side rather than by a choice of
  hypothesis. `Limit.physFieldOfDensity` synthesized `Limit.boxCoeff`-scale coefficients against
  `Limit.latticeChar` while `Limit.physicalField` synthesizes `Limit.bareTrace` against the same
  character; since the coefficient a synthesis against `latticeChar` reads off is the *mass-one*
  one, `bareTrace b t k` is the mass-one coefficient of the density `b` represents and
  `physFieldOfDensity` had to be stated at `Limit.massOneCoeff` (new, `Physical/Analysis.lean`).
  The declaration now agrees with its own docstring's `rhohat(k)`, and the redone A1 match puts the
  `nu_d` on the kernel, which is `Limit.torusConv_gradW_eq_physFieldOfDensity`'s hypothesis. Nothing
  in this module was affected either way: the identity here is between two moment *families*, not
  between two fields.
- `MATH-R10-public-clause-literal-equilibrium-propagation` -- the existence side's companion
  restatements. Only `Limit.exists_publicGlobalVlasovSolution_physicalEquilibrium` reads its
  initial trace at the dilate; the other four public carriers are still coefficient-spelled. A
  propagation of a landed technique, not a decision.
- Blueprint items 19.29 (`hvel` for a general competitor `u`, not only for the equilibrium) and
  19.32 remain open; what this module removes is the convention blocker they were stopped on.

## Interval and regime

No time variable, no `eps`, no radius, no smallness, no class hypothesis. Every statement is
unconditional in `u` (Bochner-integral junk values included), every dimension `d`, every Schwartz
`f0`, every multi-index, every mode, every velocity frequency.

## Faithfulness

`helper` -- no labelled source statement. This is the convention audit that lets `cleanLD.tex`'s own
`f0` stand, literally, in the competitor bundle.
