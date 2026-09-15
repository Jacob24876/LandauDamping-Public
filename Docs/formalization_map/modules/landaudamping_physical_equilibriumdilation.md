---
module_path: LandauDamping/Physical/EquilibriumDilation.lean
import_path: LandauDamping.Physical.EquilibriumDilation
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - schwartz
  - fourier-normalization
  - physical-side
  - r10
---

# The velocity dilation: reconstructing the **literal** physical equilibrium

## Main definitions

- `velocityDilate` -- the velocity dilation `(D f0)(v) = (2pi)^d * f0(2pi v)`, as a Schwartz
  map. The constant is the Jacobian of the substitution, chosen so that Mathlib's transform of the
  dilate is this repository's own `Limit.velocityAnalysis` of the original with no leftover factor.
- `velocityDilateInv` -- the reciprocal dilation `(2pi)^{-d} * g((2pi)^-1 v)`, the explicit inverse
  that makes `velocityDilate` onto.

## Main theorems

- `hasTemperateGrowth_twoPiSmul` -- the dilation `v |-> (2pi) v` has temperate growth, being a
  continuous linear map. This is one of the two side conditions `SchwartzMap.compCLM` asks for.
- `upper_twoPiSmul` -- the other one, the growth lower bound: `2pi > 0`, so the map does not crush
  the norm.
- `velocityDilate_apply` -- the dilate evaluated, `(2pi)^d * f0((2pi) v)`.
- `hasTemperateGrowth_invTwoPiSmul`, `upper_invTwoPiSmul` -- the same two side conditions for the
  reciprocal dilation `v |-> (2pi)^-1 v`.
- `velocityDilate_velocityDilateInv` -- `velocityDilate (velocityDilateInv g) = g`.
- `velocityDilate_surjective` -- **every Schwartz equilibrium is a dilate**. This is what makes
  reading a public theorem at `velocityDilate f0` a restatement rather than a restriction: the
  equilibrium binder still ranges over the whole Schwartz space.
- `fourier_velocityDilate` -- **the dilation identity**, `Fourier (D f0)(xi) = Fourier f0((2pi)^-1
  xi)`. One substitution in the Fourier integral: the character's exponent is invariant and the
  Haar Jacobian `MeasureTheory.Measure.integral_comp_smul` cancels the `(2pi)^d` the dilate
  carries.
- `fourier_velocityDilate_eq_velocityAnalysis` -- the two conventions reconciled: Mathlib's
  transform of the dilated equilibrium **is** `Limit.velocityAnalysis` of the undilated one, as
  functions, with no constant.
- `schwartzProfile_velocityDilate` -- how to read the public theorems' hypotheses at a dilated
  equilibrium: `Limit.schwartzProfile` of the dilate is `Limit.velocityAnalysis f0` on the chart,
  so the `L^2` and moment hypotheses become conditions on `f0` in the source's own `2pi`-free
  convention.
- `integrable_velocitySynthesis_schwartz` -- the third hypothesis of
  `Limit.velocitySynthesis_velocityAnalysis`, discharged from the Schwartz hypothesis through the
  dilation identity plus reflection.
- `velocitySynthesis_fourier_velocityDilate` -- **the inversion at the dilated equilibrium**: the
  synthesis of `Fourier (D f0)` is `f0` itself, not a rescaled proxy.
- `velocitySynthesis_const_mul` -- scalars pass through the velocity synthesis, unconditionally
  (junk values included), the same way `Limit.profileReconstruction_const_mul` does.
- `profileReconstruction_analyticMomentFamilyOfSchwartz` -- **the equilibrium's own
  reconstruction, evaluated**, at an arbitrary Schwartz `g` and every mode base point: it is
  `fourierModeNormalization d` times `velocitySynthesis (Fourier g)`. Unconditional; the family is
  supported at the zero mode so the lattice series collapses with no summability side condition.
- `profileReconstruction_velocityDilate` -- the capstone: at the dilated equilibrium the
  reconstruction is the literal `f0`, up to the mode normalization the public clause already
  divides out.
- `equilibriumSummand_velocityDilate` -- **the public clause's equilibrium summand is literally
  `f0(v)`**.

## Mathematical role

Two Fourier conventions meet at the equilibrium. This repository's pair is `2pi`-free
(`Limit.velocityAnalysis` / `Limit.velocitySynthesis`, proved mutually inverse), while
`Limit.analyticMomentFamilyOfSchwartz` is built on **Mathlib's** transform through
`Limit.schwartzProfile`. The consequence, recorded by the register entry
`MATH-R10-competitor-coefficient-convention`, is that
`Limit.EpsilonLimitEquationSetup.classicalSolution` reconstructs the equilibrium as
`velocitySynthesis (Fourier f0)`, which is not `f0` but the dilated proxy
`(2pi)^{-d} f0(./(2pi))` -- so the public initial trace compared against a proxy, and the reading
`F(0) = f0 + h_in` lived in docstring prose only.

The register listed two resolutions: redefine the competitor to subtract the proxy (disclosing a
gap rather than closing one), or change the velocity convention across the whole existence side.
Neither is needed. The mismatch is a dilation of the *argument* of one Schwartz function, and
dilation is a bijection of the Schwartz space, so it is absorbed by feeding the machinery a dilated
equilibrium rather than by changing what the machinery does with it. That is what this module
supplies, and it is why the fix is one file rather than a convention migration.

## Compatibility notes

**Purely additive.** No landed declaration changes. `Limit.schwartzProfile` and
`Limit.analyticMomentFamilyOfSchwartz` keep their definitions, and every existing consumer -- the
five public assembly files, `Limit/EpsilonLimit/HkmClass/`, the Gaussian non-vacuity witness in
`Limit/EquilibriumBridge/GaussianSchwartz.lean`, and the `(2pi)^{|alpha|}` reconciliation in
`Limit/EquilibriumBridge/SchwartzMoments.lean` -- is untouched and keeps its meaning.

The companion module `Book/PublicAssembly/GlobalEquilibrium.lean` reads the landed public global
theorem at `velocityDilate f0` and so states its initial-trace clause with the source's own `f0`.

## Deferred tasks

None introduced. The datum-side counterpart -- turning the *perturbation* summand `f_in` into a
physical `h_in(x,v)` -- is `MATH-R10-datum-physical-bridge` and is untouched here.

## Interval and regime

No time variable, no `eps`, no radius, no smallness. Every dimension `d`, every Schwartz `f0`,
every mode index, every velocity. Global on `R^d`.

## Faithfulness

`helper` -- no labelled source statement. This is the convention audit that lets `cleanLD.tex`'s
own `f0` stand in the public clause.
