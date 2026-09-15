---
module_path: LandauDamping/Book/IndependentComparator.lean
import_path: LandauDamping.Book.IndependentComparator
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: IndepMV.gevWeight_eq_sobolevGevreyWeight
    status: proved
    divergence: "The convention audit that licenses comparing `thm:MV`'s weighted displays across
      the two developments: the independently written Gevrey multiplier `e^{lam <k,eta>^s}` and
      this project's `CylinderFourier.sobolevGevreyWeight` at Sobolev order `0` are the SAME
      function. Proved, not asserted. It is a statement about the multiplier only; no clause of
      `thm:MV` is claimed by it."
  - label: thm:MV
    declaration: IndepMV.fourier_velocitySynthesis
    status: proved
    divergence: "The `2 pi`: Mathlib's `Real.FourierTransform` frequency and this project's
      velocity frequency differ by a factor of `2 pi`, so a Mathlib-only restatement of `thm:MV`
      phrased on the former must read the Gevrey weight at `2 pi w`. Proved from the landed
      `Limit.integral_velocitySynthesis_mul_conjMode`. This is blueprint Stage 2 item 5's required
      verification, discharged; `IndepMV.gevWeight_two_pi_ne` is the worked example showing the
      factor is not absorbable."
tags:
  - independent-comparator
  - fourier-convention
  - audit
  - landau-damping
  - disclosure
---

# R10 Stage 2 — the comparator, and the convention audit it rests on

## Main theorems

- `IndepMV.freqNorm_eq_latticeNorm`, `IndepMV.bracket_eq_mixedBracket`, `IndepMV.gevWeight_eq_sobolevGevreyWeight` — `|k|`, `⟨k,η⟩` and `e^{λ⟨k,η⟩^s}` are the same functions on both sides. These three are the licence to compare any weighted display across the two developments.
- `IndepMV.velChar_eq_velocityMode`, `IndepMV.posChar_eq_fourierMode` — the velocity characters are literally equal, and the position characters agree up to the box normalisation `(2π)^{-d/2}`.
- `IndepMV.fourier_velocitySynthesis` — **the `2π`**: `𝓕 (velocitySynthesis g) w = g (2π·w)`, i.e. Mathlib's Fourier frequency is `1/(2π)` times this project's velocity frequency.
- `IndepMV.gevWeight_two_pi_ne` — the worked example: in dimension `1`, at the zero spatial mode and the unit velocity frequency, `e^{√(1+4π²)} ≠ e^{√2}`, so the factor is not a harmless constant.
- `IndepMV.freqVec_eq_latticeToEuclidean`, `IndepMV.indep_field_display_eq` — the shifted frequency `t·k` of the characteristic-line weight, and the identity of the independent field display with this project's.

## Mathematical role

The only module that imports both `Book/Independent/Statement.lean` (Mathlib-only) and this
project's own development, which is what makes it the comparator. Its first job — blueprint
Stage 2 item 5 — is to **verify rather than assume** that the two vocabularies spell the same
Fourier multiplier.

### The audit's finding

Four conventions are in play and three agree. Position: `e^{ik·x}` on the `2π`-periodic box, so
`⟨∇_x⟩` has symbol `⟨k⟩` with no `2π`. Velocity, this project: `e^{i⟪η,v⟫}`, so `⟨∇_v⟩` has symbol
`⟨η⟩`, again with no `2π`. Hence the two brackets and the two Gevrey weights are equal.
**Mathlib's own `𝓕` is the fourth and is different**: `𝓕g(w) = ∫g(v)e^{-2πi⟪v,w⟫}dv`, so
`η = 2π·w`. A Mathlib-only statement phrased on `w` with a `2π`-free bracket would be a *different
theorem* that typechecks identically — and the error is anisotropic, present in the velocity slot
and absent in the position slot, so no rescaling of the frequency repairs both. This is the
surprise the blueprint budgets for, and it is real.

### A second convention difference, recorded not repaired

`cleanLD.tex` defines `E_f = ∇W ∗ (ρ − n₀)`, coefficientwise `Ê_j(k) = i k_j Ŵ(k) ρ̂(k)`, which is
`Limit.texFieldCoeff`. This project's `Limit.bareFieldCoeff` carries the **opposite sign**
(`Limit.texFieldCoeff_neg`). Nothing needs repairing — `thm:MV`'s only hypothesis on `W` is the
modulus bound, which `−W` satisfies exactly when `W` does — but a comparator must instantiate the
independent statement at `−W`.

## Downstream users

None. This is a leaf audit module.

## Compatibility notes

Importing anything from `LandauDamping.*` into `Book/Independent/Weights.lean` or
`Book/Independent/Statement.lean` would destroy the independence this module's conclusions rest
on. The import check is literal and is stated in both those files.

## Deferred tasks

- **The clause-level comparator `Limit.thm_MV_public ⟹ IndepMV.MVStatement` is not proved, and is
  disclosed rather than sketched.** The obstruction is not the conventions, which are settled
  above: it is that `IndepMV.MVConclusion` quantifies over a single `F` satisfying all four
  clauses, while this project's four clauses live at three carriers not yet identified with one
  another. Register entry `MATH-R10-comparator-carrier-gap`.
- **The synthesis identities are not discharged at the project's own solution either.**
  `Limit.HasMixedGevreyDecay.integral_normalized_pullbackReconstruction` and
  `Limit.EpsilonLimitSetup.classicalReconstruction_eq_tsum` are the landed synthesis facts, but
  both carry the velocity-integrability hypotheses of `MATH-R8-velocity-integrability`, so even
  the existence clause's comparator is blocked one step earlier than the carrier gap.
