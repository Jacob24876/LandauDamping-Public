---
module_path: LandauDamping/Limit/EpsilonLimit/ClassicalReconstruction/Synthesis.lean
import_path: LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Synthesis
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - classical-reconstruction
  - fourier-inversion
  - paley-wiener
  - normalization
---

# The velocity-side Fourier synthesis, in this repo's `2π`-free convention

## Main definitions

- `velocityMode` — the velocity character `e^{i⟪η,v⟫}`: **exponent `i⟪η,v⟫`, no `2π`**, matching `PeriodicSynthesis.fourierMode`'s `e^{ik·x}` on the position side and `Nonlinear.dtSymbol`'s `i(η − tk)` on the symbol side.
- `velocitySynthesisNormalization` — the constant `(2π)^{-d}` of the inversion, named with its own positivity lemma.
- `velocitySynthesis` — the velocity-space Fourier inversion `(𝒮g)(v) = (2π)^{-d}∫g(η)e^{i⟪η,v⟫}dη`.

## Main theorems

- `velocityMode_def`, `norm_velocityMode`, `continuous_velocityMode_freq`, `continuous_velocityMode_pos` — the character unfolds by `rfl`, is unimodular, and is continuous in each of its two slots. The velocity-slot continuity is what R8 Stage 2's *joint* `(t,x,v)` continuity consumes.
- `velocitySynthesisNormalization_pos`, `velocitySynthesisNormalization_nonneg` — positivity of the normalization.
- `velocitySynthesis_def`, `velocitySynthesis_eq_fourier` — **the convention bridge**: `velocitySynthesis g v = (2π)^{-d}·𝓕 g (−(2π)⁻¹ • v)`, the single place the repo's `2π`-free convention is reconciled with Mathlib's `e^{-2πi⟪v,η⟫}`.
- `contDiff_velocitySynthesis` — **the Paley–Wiener direction the packet needs**: integrability of every velocity-polynomial moment `‖η‖ⁿ‖g η‖` gives `C^N` smoothness of the synthesis in `v`, at every `N` including `∞`.
- `norm_velocitySynthesis_le` — the synthesis is bounded by `(2π)^{-d}` times the `L¹` mass of its frequency profile, uniformly in `v` and unconditionally.

## Mathematical role

The `η ↦ v` half of R8's double Fourier inversion. `PeriodicSynthesis` (in
`Base/FieldTrace/Field.lean`) already supplies the `k ↦ x` half with its `2π` convention pinned as
a theorem; this module is its velocity-space companion, and carries the same discipline: the
convention lives in the definition and in exactly one bridge lemma, so no downstream proof can
drift on the normalization.

`contDiff_velocitySynthesis` is the mechanism of blueprint item 2 — the Paley–Wiener implication
"exponential decay in the frequency ⟹ genuine smoothness in the physical variable", which R3's
Schwartz-bridge packet used in the forward direction and this packet uses in reverse. It needs no
Gevrey-in-`v` Banach carrier, which the R8 scoping confirmed twice is absent from this tree and
unnecessary.

## Downstream users

`LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction`.

## Compatibility notes

**The `2π` surprise this module exists to avoid.** The repo's velocity transform is the
source-normalized one, `ĝ(η) = ∫g(v)e^{-i⟪v,η⟫}dv`, with no `2π` in the exponent: that is what
makes `Nonlinear.dtSymbol t k η j = i(η − tk)ⱼ` the symbol of `∇_v` in profile variables, and it is
what `Base/CoordSobolev/SrcFourierDeriv.lean` records (`srcFtCLM = 𝓕 ∘ (2π)⁻¹-dilation`, so that
`(2πi)·(2π)⁻¹ = i`). Mathlib's `𝓕` carries `e^{-2πi⟪v,η⟫}`. Writing the inversion naively against
Mathlib's `𝓕⁻` would synthesize `e^{2πi⟪η,v⟫}` and disagree with every symbol in this project by a
`2π` per derivative. The dilation in `velocitySynthesis_eq_fourier` is the same `(2π)⁻¹` that
`srcFtCLM` already uses on the forward side; the extra `neg` is what distinguishes an inverse
transform from a transform.

**Status is `production`.** Nothing here is conditional: `contDiff_velocitySynthesis` takes an
integrability family that `HasMixedGevreyDecay.integrable_fiber` supplies unconditionally from an
exhibited class — and, since R8 Stage 1b, from the landed `ε`-limit representative itself — and
every other statement is unqualified.

**Promotion.** `velocityMode`/`velocitySynthesis` and their bridge are Vlasov-free and are a
plausible `AnalysisBase` promotion candidate alongside `CylinderFourier.srcFtCLM`, whose forward
counterpart they mirror. Not promoted in this packet: they exist here to serve `PeriodicSynthesis`,
which the base has deliberately declined to carry.

## Deferred tasks

None.
