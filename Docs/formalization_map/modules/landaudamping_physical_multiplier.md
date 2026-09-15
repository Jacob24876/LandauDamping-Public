---
module_path: LandauDamping/Physical/Multiplier.lean
import_path: LandauDamping.Physical.Multiplier
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - harmonic-analysis
  - fourier
  - multiplier
  - physical-side
  - uniqueness
  - normalization
---

# The Fourier-multiplier engine for the analysis map

## Main definitions

- `boxCoeffConst` — the constant carried by `Limit.boxCoeff`, `(fourierModeNormalization d)⁻¹ ·
  ((2π)^d)⁻¹`. A named `def` with its own positivity lemma, not an inlined expression.

## Main theorems

- `boxCoeffConst_pos`, `boxCoeffConst_nonneg` — the positivity pair.
- `boxCoeffConst_eq_fourierModeNormalization` — **the normalization pin**: `boxCoeffConst d =
  fourierModeNormalization d`, i.e. `(2π)^{d/2}·(2π)^{-d} = (2π)^{-d/2}`. Proved, not asserted in
  a docstring, because a slipped exponent here rescales every Layer C envelope.
- `isGlobalCoordinateDerivative_coordDerivX`, `periodicX2pi_coordDerivX` — for an everywhere
  differentiable `w`, `CoordSobolev.coordDerivX j w` is a global coordinate derivative in
  `Geometry.IsGlobalCoordinateDerivative`'s sense, and it inherits `PeriodicBox.PeriodicX2pi` from
  `w`. The second is `AnalysisBase`'s `Geometry.periodic_coordinateDerivative` in the
  `coordDerivX` spelling — reuse, not a second proof.
- `boxCoeff_coordDerivX` — **the position multiplier**: `boxCoeff (∂_{x_j} w) k = i k_j ·
  boxCoeff w k`. Both sides descend to the torus through `Limit.boxCoeff_eq_mFourierCoeff`, where
  `CylinderFourier.mFourierCoeff_coordDerivX_lift` supplies the identity and the two
  `(fourierModeNormalization d)⁻¹` factors cancel.
- `velocityAnalysis_eq_fourier` — **the dilation bridge**: `velocityAnalysis g ξ = 𝓕 g ((2π)⁻¹ •
  ξ)`. Unconditional; composed from the landed `velocityAnalysis_eq` and
  `velocitySynthesis_dilation`, whose `(2π)^{-d}` normalizations cancel exactly.
- `fourierSMulRight_neg_innerSL_apply` — Mathlib's bundled multiplier
  `VectorFourier.fourierSMulRight (-innerSL ℝ)` read at a direction `e`, i.e. the scalar
  `2π i ⟪w, e⟫`.
- `velocityAnalysis_fderiv_single` — **the velocity multiplier**: `velocityAnalysis (∂_{v_j} g) ξ
  = i ξ_j · velocityAnalysis g ξ`, under Mathlib's `Real.fourier_fderiv` hypotheses verbatim.
- `norm_exp_neg_I_mul_ofReal` — the conjugate character of a real phase is unimodular; the only
  fact the two sup bounds use about either character.
- `norm_boxCoeff_le`, `norm_velocityAnalysis_le` — the `L¹` sup bounds, with constant
  `boxCoeffConst d` on the box and no constant in velocity.

## Mathematical role

Layer C of `_formalization/r10_physical_uniqueness.blueprint.md` budgets a weighted envelope for
the physical competitor's coefficient field. Every term of that budget is a derivative of a
physical function read through the analysis map, and the only way to price it is to turn the
derivative into a polynomial factor on the coefficients. This module is exactly those two
identities plus the trivial `L¹` bound that converts a coefficient into a mass. Stating them once
here rather than re-deriving them per estimate is what keeps the Layer C items short, and it is
also what confines the packet's `2π` bookkeeping to a single file.

**The two signs are derived, not transcribed.** Both analysis maps integrate against the
*conjugate* character `e^{-i⟪·,·⟫}`, so one integration by parts produces `+i` times the
frequency:

    ∫ ∂_j g · e^{-i⟪ξ,v⟫} dv = -∫ g · ∂_{v_j} e^{-i⟪ξ,v⟫} dv = i ξ_j ∫ g · e^{-i⟪ξ,v⟫} dv .

On the position side the sign is carried by the landed
`CylinderFourier.mFourierCoeff_coordDerivX_lift`. On the velocity side it comes out of Mathlib's
`Real.fourier_fderiv`, whose multiplier is `2πi⟪w, e⟫`, evaluated at the dilated frequency
`w = (2π)⁻¹ • ξ`: the `2π` of Mathlib's character and the `(2π)⁻¹` of the dilation cancel
**exactly**, leaving `i ξ_j` with no compensating factor anywhere (blueprint risk R3).

## Interval and regime

Every dimension `d`, every coordinate `j`, every lattice frequency `k`, every velocity frequency
`ξ`. The position multiplier asks that `w` be continuous, `2π`-periodic, everywhere
differentiable, and have continuous `j`-th coordinate derivative; the velocity multiplier asks
Mathlib's three hypotheses verbatim (`g` integrable, differentiable, with integrable Fréchet
derivative). The two sup bounds are **unconditional** — they hold at the Bochner integral's junk
value, where both sides collapse to `0`. The position bound lives on the box
`Q_d = (0, 2π]^d`, the velocity bound on all of `ℝ^d`.

## Downstream users

None yet. This is the engine Layer C's weighted-envelope items (blueprint 19.16–19.30) are
stated against; `boxCoeff_coordDerivX` is what prices an `x`-derivative, and
`velocityAnalysis_fderiv_single` what prices a `v`-derivative, of a competitor's moment.

## Compatibility notes

- **The statement of `norm_boxCoeff_le` carries no integrability hypothesis.** The commissioning
  brief displayed one; it is not needed, and the unconditional form is strictly stronger — both
  sides are junk-safe, so at a `u` not integrable on the box the bound reads `0 ≤ 0`. This matches
  the landed precedent `Limit.norm_velocitySynthesis_le`, which is likewise unconditional. A
  caller that has integrability simply does not pass it.
- **`fourierSMulRight_neg_innerSL_apply` exists because of a defeq-but-not-syntactic trap.**
  `VectorFourier.fourierSMulRight` takes a *linear* pairing `V →L[ℝ] W →L[ℝ] ℝ`, so the
  `-innerSL ℝ` inside the goal has its semilinearity hom unified with `RingHom.id ℝ`, whereas
  `innerSL ℝ` is declared at `starRingEnd ℝ`. `rw [ContinuousLinearMap.neg_apply]` and
  `simp [innerSL_apply_apply]` therefore both fail to fire on a goal that visibly contains
  `((-innerSL ℝ) w) e`, and a defeq-checking `change` closes it. This is a second instance of the
  `AGENTS.md` "Known issues" entry about `pullback_coordDerivX_v`; the two subterms are `rfl`-equal.
- **`EuclideanSpace.inner_single_right` is likewise not `rw`-able here.** Its `inner` instance is
  `RCLike.innerProductSpace` at `𝕜 = ℝ`, the ambient one is `RCLike.toInnerProductSpaceReal`, and
  Mathlib itself records the two as `rfl`-equal. `velocityAnalysis_fderiv_single` applies the
  lemma as a term and finishes with `simpa`.
- The module imports `AnalysisBase.Geometry.CoordinatePartials` — the first module of this
  repository to do so. It is needed for `Geometry.IsGlobalCoordinateDerivative` and
  `Geometry.periodic_coordinateDerivative`, and the alternative was a second, local proof that
  the coordinate derivative of a periodic function is periodic.
- No source `label:` applies to any declaration here, hence no `alignment:` row: these are
  helpers, and the normalization claim the module makes about itself
  (`boxCoeffConst_eq_fourierModeNormalization`) is proved rather than asserted.

## Deferred tasks

- **Promotion candidate to `AnalysisBase`, not promoted in this packet.** Nothing in this file
  mentions Vlasov, a plasma, a field or Landau damping: it is the Fourier-multiplier calculus of a
  periodic box times a Euclidean velocity space, stated against this repository's normalization
  conventions. It travels with the same promotion batch as `Physical/Analysis.lean`,
  `Physical/TorusDescent.lean` and `Physical/VelocityInversion.lean`, all of which record the same
  candidacy, and for the same reason: the promoted interface should be the one Layers C–E actually
  spend, not the one guessed before they are written.
- `fourierSMulRight_neg_innerSL_apply` and `norm_exp_neg_I_mul_ofReal` are pure Mathlib shims and
  would belong upstream, or at least in the promoted batch, rather than beside the two multipliers.
