---
module_path: LandauDamping/Limit/GlobalData/QuadPairing.lean
import_path: LandauDamping.Limit.GlobalData.QuadPairing
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - pairing
  - gevrey
  - summability
  - integrability
---

# `LandauDamping/Limit/GlobalData/QuadPairing.lean`

P22 **Layer E part 1** — the engine every analytic licence of `Limit.RegQuadLicence` and
`Limit.QuadEstLicence` runs on.

## Main theorems

- `aestronglyMeasurable_fibre_of_coeffMeasure` — a field measurable for `coeffMeasure` is
  measurable on **every** velocity fibre.
- `lintegral_ofReal_exp_neg_mixedBracket_ne_top` — the stretched-exponential majorant has finite
  mass on one fibre.
- `integrable_conj_mul_of_exp_le` — fibrewise integrability of a pairing integrand from the
  majorant.
- `summable_norm_integral_of_exp_le` — absolute mode-summability from the same majorant, with **no**
  measurability hypothesis.
- `pairingSplit_of_exp_le` — both, packaged as `Limit.PairingSplit`.
- `exists_norm_gevreyMul_exp_le` — the majorant for one Gevrey-weighted carrier, at every Sobolev
  order.
- `exists_prod_norm_gevreyMul_exp_le` — the majorant for a product of two, with only the first
  factor's decay spent.
- `pairingSplit_gevreyMul_of_gevBound` — `Limit.PairingSplit` at two Gevrey-bounded, fibrewise
  measurable data.
- `summable_norm_integral_gevreyMul_of_gevBound` — the `habs`/`ShearPairAbs` shape at the same.

## Mathematical role

Every clause of the two P22 licence bundles is one of exactly two qualitative statements about a
`Limit.coeffPairing` slot: fibrewise integrability of `conj(x̂(k,·))·ŷ(k,·)`, or absolute
summability of `∑_k ‖∫ …‖`. Both follow from **one** pointwise hypothesis,

    ‖x̂(k,η)‖·‖ŷ(k,η)‖ ≤ C·e^{−gap·⟨k,η⟩^{s}} ,

whose mode-summed fibre integral is finite by
`Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`. This module states the two conclusions at
that hypothesis, and then supplies the hypothesis from a pair of `Limit.GevBound` envelopes on the
Gevrey-weighted carrier `Limit.gevreyMul` — the only shape the bundles use.

`Limit.exists_sobolevGevreyWeight_gevBound_exp_le_order` (P22 Layer D) converts a Gevrey envelope at
**any** positive radius into a stretched-exponential bound at **every** real Sobolev order, at the
cost of a quarter of the radius; so the weighted carrier inherits the majorant at every order, and a
*product* inherits it with only the first factor's decay spent — the second is bounded by its own
constant. That last step is deliberately lossy and costs nothing, because both conclusions are
qualitative.

## Downstream users

`Limit/GlobalData/{QuadCancel,QuadForcing,QuadEst}.lean` — the three licence discharges.

## Compatibility notes

- **The summability half assumes no measurability at all.** `‖∫ f‖ₑ ≤ ∫⁻‖f‖ₑ`
  (`MeasureTheory.enorm_integral_le_lintegral_enorm`) is unconditional, and a non-integrable Bochner
  integral is `0`, whose norm is below every majorant. Measurability enters only in the
  integrability half, where `Integrable`'s first component genuinely needs it.
- **`aestronglyMeasurable_fibre_of_coeffMeasure` closes a gap this repository had recorded as
  open.** `Limit/Smoothing/Term.lean`'s `aestronglyMeasurable_sepsMomentTerm_fibre` docstring said
  "`coeffMeasure = count ⊗ volume` has no landed product-to-fibre bridge in either repository", and
  that sentence has been corrected in the same commit. The bridge is
  `MeasureTheory.AEStronglyMeasurable.prodMk_left` plus the fact that a `Measure.count`-null set of
  a `MeasurableSingletonClass` type is empty, so "almost every mode" is "every mode".
- **No sign condition on `t` and no multi-index anywhere.** This is the carrier-level engine only.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** Every declaration is a helper; none formalizes a displayed statement of
  `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`. What they replace are the source's
  *silent* standing assumptions `ass:P08-S`/`ass:P08-R`, which carry no equation number.
- **`PROM-P22-coeffmeasure-fibre`** — `aestronglyMeasurable_fibre_of_coeffMeasure` mentions no
  object of this project and belongs beside `AnalysisBase`'s own `coeffMeasure`; it ships with the
  next cross-repository batch, not on its own.
- **`HYG-axioms-audit-hard-cap`** — these declarations are not added to `Meta/AxiomsAudit.lean`, for
  the same reason P22 Layers A, C and D did not add theirs.
