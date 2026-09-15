---
module_path: LandauDamping/Physical/CoeffMultiplier.lean
import_path: LandauDamping.Physical.CoeffMultiplier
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
---

# The multiplier identities on the mixed analysis map

## Main theorems

- `physCoeff_fderiv_velocity` — **the velocity multiplier on `Limit.physCoeff`**:
  `physCoeff (∂_{v_j} u) k ξ = i ξ_j · physCoeff u k ξ`. The position integral is untouched, so
  `Limit.velocityAnalysis_fderiv_single` applies at each frozen `x` and `Limit.boxCoeff_const_mul`
  pulls the constant out of the box integral.
- `continuous_velocityChar` — the velocity character `v ↦ e^{-i⟪ξ,v⟫}` is continuous. Together with
  `Limit.norm_exp_neg_I_mul_ofReal` (its modulus is `1`) this is all either parametric integral of
  the module uses about it.
- `aestronglyMeasurable_fderiv_fibre`, `norm_fderiv_fibre_le` — the fibrewise Fréchet derivative
  `v ↦ D_x u(·, v)(x)` is measurable, and bounded by `d · G` when each of the `d` coordinate
  derivatives is bounded by `G`. Both go through `CoordSobolev.fderiv_eq_sum_coordDerivX`; the
  bound additionally uses `CoordSobolev.norm_projSmulRight_le`.
- `integrable_velocityChar_smul_fderiv` — the candidate derivative's integrand
  `v ↦ e^{-i⟪ξ,v⟫} · D_x u(·, v)(x)` is integrable.
- `hasFDerivAt_velocityAnalysis` — **differentiation under the velocity integral, in the Fréchet
  form**: `D_x (∫ u(·, v) e^{-i⟪ξ,v⟫} dv)(x) = ∫ e^{-i⟪ξ,v⟫} · D_x u(·, v)(x) dv`. This is
  Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le` with dominating function `d · G` and
  the neighbourhood taken to be all of `X d`.
- `coordDerivX_velocityAnalysis` — the same statement read at one coordinate:
  `∂_{x_j} (∫ u(·, v) e^{-i⟪ξ,v⟫} dv)(x) = ∫ ∂_{x_j} u(x, v) e^{-i⟪ξ,v⟫} dv`. The evaluation is
  pulled through the Bochner integral by `ContinuousLinearMap.integral_apply`.
- `physCoeff_coordDerivX` — **the position multiplier on `Limit.physCoeff`**:
  `physCoeff (∂_{x_j} u) k ξ = i k_j · physCoeff u k ξ`. The previous item moves the derivative
  outside the velocity integral, after which `Limit.boxCoeff_coordDerivX` applies to
  `w := fun y => velocityAnalysis (u y) ξ`.
- `norm_physCoeff_le` — **the `L¹` sup bound on the mixed map**:
  `‖physCoeff u k ξ‖ ≤ boxCoeffConst d · ∫ ‖u‖ d(physProdMeasure d)`. Both characters are
  unimodular, so the only surviving constant is `Limit.boxCoeffConst d = (2π)^{-d/2}`; Fubini
  (`MeasureTheory.integral_integral`) recognises the iterated integral of `‖u‖` as the joint one.
- `norm_physMomentCoeff_le` — the same bound for the `α`-th velocity moment's coefficient field,
  i.e. the form Layer C calls. `Limit.physMomentCoeff u α` is `Limit.physCoeff (v^α u)` and
  `Limit.physMoment α u` is the joint function `v^α u`, both by definition, so it is the previous
  bound at that argument.

## Mathematical role

`LandauDamping/Physical/Multiplier.lean` lands the two Fourier-multiplier identities one variable
at a time, on `Limit.boxCoeff` and on `Limit.velocityAnalysis` separately. The physical uniqueness
argument spends them on the **mixed** map `Limit.physCoeff`, where a weighted pointwise envelope

    ⟨k, ξ⟩^{2N} · ‖physCoeff u k ξ‖  ≲  (an L¹ norm of pure derivatives of u)

is what every size field of `Limit.UnregClassOn` and the polynomial envelope
`Limit.HasPolynomialEnvelopeOn` are Cauchy–Schwarz consequences of. This module is the three
ingredients that envelope is built from — the two lifted identities and the `L¹` sup bound — and
nothing beyond them; the envelope itself is assembled elsewhere.

**Why the analytic step needs the full Fréchet derivative.** `CoordSobolev.coordDerivX j f x` is
`fderiv ℝ f x (coordinateDirection j)`, and `fderiv` is the junk value `0` where `f` is not
differentiable. A statement about *one* coordinate derivative of the parametric integral
`y ↦ ∫ u(y, v) e^{-i⟪ξ,v⟫} dv` is therefore not a one-dimensional statement: it presupposes that
the integral is differentiable at `x` in every direction. The vehicle is consequently Mathlib's
`hasFDerivAt_integral_of_dominated_of_fderiv_le` rather than its `hasDerivAt` sibling, and the
domination hypothesis has to control the derivative in every coordinate rather than only in the
differentiated one. `physCoeff_coordDerivX` needs the same full differentiability anyway, because
`Limit.boxCoeff_coordDerivX` asks for `∀ x, DifferentiableAt ℝ w x` — which is why
`hasFDerivAt_velocityAnalysis` is stated as its own theorem instead of being inlined into
`coordDerivX_velocityAnalysis`.

## Interval and regime

Every dimension `d`, every coordinate `j`, every lattice frequency `k`, every velocity frequency
`ξ`, every base point `x`. The domain is the box `Q_d = (0, 2π]^d` times all of `ℝ^d`, with joint
reference measure `Limit.physProdMeasure d`. The two sup bounds carry the single constant
`Limit.boxCoeffConst d = (2π)^{-d/2}` and no other; they are the only statements of the module that
mention the joint measure.

## Downstream users

None yet. This is the ingredient list for Layer C of
`_formalization/r10_physical_uniqueness.blueprint.md`: the weighted envelope, and through it every
size field of the physical competitor's `Limit.UnregClassOn` data, is assembled from
`physCoeff_coordDerivX`, `physCoeff_fderiv_velocity` and `norm_physMomentCoeff_le`.

## Compatibility notes

- **The domination hypotheses of `coordDerivX_velocityAnalysis`, `hasFDerivAt_velocityAnalysis` and
  `physCoeff_coordDerivX` quantify over every coordinate `i : Fin d`, not only over the
  differentiated coordinate `j`.** This is forced by the paragraph above — building the Fréchet
  derivative out of coordinate derivatives needs all `d` of them — and it is the same helper
  adjustment `CoordSobolev.coordDerivX_intervalIntegral` records, for the same reason. The price is
  one factor `d` inside the dominating function; it never reaches a statement.
- **`physCoeff_coordDerivX` carries two dominating functions, `G` and `G₀`, and a fibrewise
  continuity hypothesis `hdcont`.** They are exactly what `Limit.boxCoeff_coordDerivX`'s regularity
  package for `w := fun y => velocityAnalysis (u y) ξ` costs: `G₀` dominates `u` itself and gives
  `Continuous w` through `MeasureTheory.continuous_of_dominated`, `G` dominates the coordinate
  derivatives and gives both `DifferentiableAt ℝ w` (through `hasFDerivAt_velocityAnalysis`) and,
  with `hdcont`, `Continuous (coordDerivX j w)`. `2π`-periodicity of `w` is a congruence of the
  velocity integral, so `hper` is asked fibrewise on `u`. A `C^K` competitor with `K` large meets
  all of them, and `hdcont` is asked only at the differentiated coordinate `j`.
- **`physCoeff_coordDerivX` takes `j : Fin d` as its first explicit argument**, before `u` and the
  hypotheses, because `hdcont` mentions `j`. This also matches the argument order of
  `Limit.boxCoeff_coordDerivX`, which it wraps. `coordDerivX_velocityAnalysis` keeps `j` late,
  since none of its hypotheses mention it.
- **Both `L¹` sup bounds keep their integrability hypothesis, although the two single-variable
  bounds they are built from (`Limit.norm_boxCoeff_le`, `Limit.norm_velocityAnalysis_le`) dropped
  theirs.** The pointwise chain is indeed junk-safe, but the last step is Fubini
  (`MeasureTheory.integral_integral`), which is *not*: without joint integrability the iterated
  integral of `‖u‖` and the joint integral against `Limit.physProdMeasure d` need not agree, and
  the right-hand side would be the wrong quantity rather than a weaker one. The hypothesis is used
  twice more, for `MeasureTheory.Integrable.integral_norm_prod_left`, which is what makes the outer
  `integral_mono_of_nonneg` legitimate.
- `Limit.physProdMeasure d` is `(boxMeasure d).prod volume` by `rfl`, and
  `CylinderFourier.Internal.TorusBox.boxMeasure d` is `volume.restrict (sourceBox d)` by `rfl`, so
  `norm_physCoeff_le` moves between the set-integral spelling of `Limit.norm_boxCoeff_le` and the
  measure spelling of Fubini with a single `rfl`-backed rewrite and no measure-theoretic lemma.
- No source `label:` applies to any declaration here, hence no `alignment:` row: these are helpers
  lifting two already-landed identities from one variable to two.

## Deferred tasks

- **Promotion candidate to `AnalysisBase`, not promoted in this packet.** Nothing in this file
  mentions Vlasov, a plasma, a field or Landau damping: it is differentiation under a Fourier
  integral and the resulting multiplier calculus on a periodic box times a Euclidean velocity
  space. It travels with the same batch as `Physical/Analysis.lean`, `Physical/Multiplier.lean`,
  `Physical/TorusDescent.lean` and `Physical/VelocityInversion.lean`, which record the same
  candidacy for the same reason: the promoted interface should be the one Layers C–E actually
  spend.
- `aestronglyMeasurable_fderiv_fibre` and `norm_fderiv_fibre_le` are pure `CoordSobolev` calculus —
  they mention no Fourier object at all — and belong beside
  `CoordSobolev.fderiv_eq_sum_coordDerivX` in `Base/CoordSobolev/ParamIntegralCoord.lean` rather
  than here. They are stated locally in this packet so that the parametric-integral argument is
  readable in one file; moving them is a separate commit, together with the private
  `norm_fderiv_le_of_coordDerivX_le` of that module, which `norm_fderiv_fibre_le` re-derives only
  because it is private.
