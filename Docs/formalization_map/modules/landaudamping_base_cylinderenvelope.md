---
module_path: LandauDamping/Base/CylinderEnvelope.lean
import_path: LandauDamping.Base.CylinderEnvelope
namespace: CylinderFourier
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - cylinder-measure
  - product-measure
  - probability-factor
  - lp-membership
  - envelope
  - torus-fourier-coefficient
  - promotion-candidate
---

# `L^2` membership on the cylinder from a velocity envelope

The position factor of `cylinderMeasure d n` has mass one, so a function on the cylinder dominated
by a function of the *velocity alone* inherits that majorant's `L^2` norm exactly -- no constant, no
loss. This module is that fact and its transport to the torus Fourier fibre.

## Main theorems

- `lintegral_cylinderMeasure_comp_snd` -- the velocity marginal of `cylinderMeasure d n` is Lebesgue measure, in the form an `lintegral` of a velocity-only integrand needs. Stated in `[0, infinity]`, so both sides may be infinite and no finiteness is assumed.
- `eLpNorm_comp_snd` -- the `L^2` norm of a velocity-only function is the same computed on the cylinder as on the velocity space.
- `memLp_two_of_velocity_envelope` -- **the headline**: a pointwise bound `|F p| <= Phi p.2` with `Phi` in `L^2` of Lebesgue measure gives `MemLp F 2 (cylinderMeasure d n)` **and** the norm comparison, as a conjunction.
- `norm_mFourierCoeff_le_of_ae_bound` -- a cylinder-wide envelope bounds every torus Fourier coefficient of almost every position slice, with the bound uniform in the mode because the envelope does not depend on it.
- `integrable_mFourierCoeff_torusSlice_of_envelope` -- an `L^1` velocity envelope makes each slice coefficient integrable in the velocity, with a mode-uniform `L^1` bound, both concluded together.

## Mathematical role

`MemLp _ 2 (cylinderMeasure d n)` was, before this file, proved nowhere in either repository from a
bound -- grepped over both trees, and the hits were prose only. These five declarations are the
shortest route from "my representative is dominated by a decaying function of the velocity" to an
honest element of `CylinderL2 d n`, and the last two are the route from the same envelope to the
`L^1`-in-velocity slice data that P08 slice 7's coefficient identities spend.

The finiteness is in **conclusion position** throughout, deliberately.
`memLp_two_of_velocity_envelope` concludes a conjunction because the norm comparison alone is
satisfiable with both sides infinite, i.e. with `F` outside the space;
`integrable_mFourierCoeff_torusSlice_of_envelope` pairs the `Integrable` with its `L^1` bound
because a non-integrable Bochner integral is `0` and the bound alone would be satisfiable with the
object absent. This repository has met that failure mode six times.

`norm_mFourierCoeff_le_of_ae_bound`'s `almost every v` is forced rather than chosen: `F` is an `L^2`
class, `Lp.coeFn F` is an arbitrary member of it, and the hypothesis is itself only a.e. on the
cylinder.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/DtWitness.lean`: `memLp_dtField` and
`memLp_profile_of_dtEnvelope` are `memLp_two_of_velocity_envelope` at two different fields;
`profileSliceRegular_dtField` is `integrable_mFourierCoeff_torusSlice_of_envelope` twice; and
`norm_isDtCoeff_witness` is `lintegral_cylinderMeasure_comp_snd` at the squared enorm of a Schwartz
function.

## Compatibility notes

`norm_mFourierCoeff_le_of_ae_bound` cites `CylinderFourier.norm_mFourierCoeff_le`, which lives in
`Base/TorusLineDeriv/Engine.lean`. That lemma was in `Gevrey/Nonlinear/Interface/Convolution.lean`
until 2026-08-07 and was moved so that a `Base/` module could reach it (gate G4-c-i of
`_formalization/p08_h1_synthesis_bridge.blueprint.md`); nothing was restated and no duplicate
exists.

## Deferred tasks

**No `alignment:` row, and that is the plan's own decision.** All five declarations are helpers in
`_formalization/p08_h1_synthesis_bridge.blueprint.md` (items 1-3, 5-6), each `faithfulness: exact`
with no source `label:`; §7 of that blueprint assigns rows only to items 7, 8, 11, 13, 15-17, 20 and
23, of which only 20 and 23 are in the approved scope and both are in
`Gevrey/Nonlinear/DtWitness.lean`. The `ass:P08-S` weakening these five feed is recorded on
`DtEnvelope`'s row there, where the hypothesis is actually bundled.

Nothing here mentions a field, a density, a solution or a Gevrey radius: it is `L^2` membership on a
product measure whose first factor is a probability measure, plus the mass-one Fourier coefficient
bound. Promotion candidate for `AnalysisBase/HarmonicAnalysis/Cylinder/`, beside
`Plancherel/CoeffIntegral.lean`, in the batch tracked by `PROM-P08-base`. It is here rather than
there because the promotion is a cross-repo round trip and this run had to land P08 Lean.

The `ass:P08-S` row above stays `partial` and will stay `partial`: the source's hypothesis is
smoothness plus Schwartz decay, and nothing in this module or its consumers derives an envelope for
`S_eps f_eps` itself (register entry `MATH-P08-Seps-dtbundle`).
