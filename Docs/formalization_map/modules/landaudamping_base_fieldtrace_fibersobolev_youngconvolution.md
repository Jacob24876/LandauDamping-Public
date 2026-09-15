---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/YoungConvolution.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.YoungConvolution
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - young-inequality
  - convolution
  - minkowski
  - translation-invariance
  - d1-quarantine
  - landau-damping
---

# Young's convolution inequality `L¹ ∗ L² → L²` on `X d`

P00A's `M008.c`. Ten declarations (nine `private`), arriving with Phase 4 Stage 5 slice 4.

For `f ∈ L¹` and `g ∈ L²` the analyst convolution is a.e. defined, lies in `L²`, and satisfies
`‖f ∗ g‖_{L²} ≤ ‖f‖_{L¹}·‖g‖_{L²}`. **This is what puts `J_ε h_k = ϑ̂_ε ∗ S_ε a k` in `L²`**:
`M008.b` gives the kernel in `L¹`, `M008.a` the fibre in `L²`.

## Main theorems

- `young_convolution_L2_X` — **the deliverable**, and the only public declaration. Three
  conjuncts: a.e. definedness, `L²`-membership, and the norm bound.

The nine supporting lemmas are `private`, matching the source: they are Minkowski and
translation-invariance plumbing, not a reusable surface.

- `lintegral_rpow_lintegral_le_aemeasurable_X` — the `AEMeasurable` upgrade of the base's
  integral-Minkowski inequality. Re-derived because the base's copy is `private`.
- `eLpNorm_integral_le_lintegral_eLpNorm_X` — the vector-valued continuous Minkowski surface,
  the base's proof with the measure abstracted from `volume` on `ℝ`.
- `eLpNorm_comp_sub_right_X` — translation invariance of `eLpNorm` on `X d`.
- `aestronglyMeasurable_convolutionIntegrand_X` — joint measurability of `(η,ξ) ↦ f ξ·g (η−ξ)`.
- `ae_aestronglyMeasurable_convolutionIntegrand_slice_X` — its per-slice transfer.
- `eLpNorm_convolutionIntegrand_slice_X` — the inner slice norm, **independent of `ξ`**, which is
  what translation invariance buys and what makes the outer integral factor.
- `lintegral_eLpNorm_convolutionIntegrand_X` — the outer integral collapsing to the product.
- `lintegral_eLpNorm_convolutionIntegrand_ne_top_X` — its finiteness.
- `ae_integrable_convolutionIntegrand_X` — a.e. definedness of the slices.

**The a.e.-definedness conjunct is not decoration.** A Bochner integral of a non-integrable
function is junk `0`, so without it the convolution would be defined but meaningless on a
possibly large set — exactly the failure mode `Volterra/Uniqueness.lean` had to guard against
for `volterraOp_sub`. Same discipline, second occurrence in Phase 4.

## What the base supplies, and what it does not

Three findings, each affecting how much was ported:

- **`Volterra.lintegral_rpow_lintegral_le` is a base citation and fully general** — stated for
  arbitrary σ-finite/s-finite measures on arbitrary measurable spaces, so it applies to `volume`
  on `X d` unchanged. This is the genuinely hard ingredient and none of it is re-proved.
- **Its `AEMeasurable` upgrade is in the base but `private`**, so it is re-derived here. The
  upgrade is needed because the vector-valued surface supplies `‖F η ξ‖ₑ`, which is only
  `AEMeasurable`. **A `private` in the base forcing a duplicate downstream is worth recording**:
  the fix at promotion time is to drop the `private`, not to keep two copies.
- **`Volterra.eLpNorm_integral_le_lintegral_eLpNorm` is specialized to `ℝ`**, so the
  parametric-integral surface is re-stated over a general σ-finite measure. The proof is the
  base's, unchanged; only the measure is abstracted. `Volterra.young_convolution_Lp` is likewise
  on `ℝ` and unusable.

So `M008.c` is a **generalization of existing base content from `ℝ` to a general measure**, not
new mathematics. The two facts genuinely specific to `X d` are both instances of `volume` on
`Fin d → ℝ` being an additive Haar measure: translation invariance of `eLpNorm`, and joint
measurability of the convolution integrand through the difference map.

## Downstream users

The convolution-smoothness and fibre-bound arguments of slices 5–6.

## Compatibility notes

- Imports `Mathlib`, `AnalysisBase.HarmonicAnalysis.ConvolutionLp` and the slice-4
  `GaussianKernelBounds` module.
- **Nine of ten declarations are `private`**, as in the source. `formalization_index coverage`
  indexes them, so they appear on this page, but they are not an API.
- **No `alignment:` rows.** `M008.c` is a milestone step; the source itself describes it as
  "reusable Euclidean Young convolution", independent of all packet objects.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1899–2141 at
  TestProject tag `phase4-reference` (`d806e17`), with `Volterra.lintegral_rpow_lintegral_le` now
  resolving to `AnalysisBase`'s.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **This module should not exist in the end state.** The right fix is to generalize
  `AnalysisBase.HarmonicAnalysis.ConvolutionLp` in place — widen
  `eLpNorm_integral_le_lintegral_eLpNorm` and `young_convolution_Lp` from `volume` on `ℝ` to a
  general measure, and un-`private` the `AEMeasurable` upgrade — then delete this file. The
  source's own note anticipates this ("a candidate for promotion to a shared convolution module,
  deferred to `M014`"). Not done here because widening a base signature is a cross-repository
  edit, which decision `D1` routes through a batch. **Add it to the promotion batch alongside
  `CoordSobolev`, `MultiIndex` and `CountableMinkowskiL2`.**
