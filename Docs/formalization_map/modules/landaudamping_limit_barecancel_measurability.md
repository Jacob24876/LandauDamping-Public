---
module_path: LandauDamping/Limit/BareCancel/Measurability.lean
import_path: LandauDamping.Limit.BareCancel.Measurability
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - uniqueness
  - measurability
  - shear
---

# Measurability of the exact-cancellation integrands, unregularized

## Main theorems

- `continuous_mixedBracket_rpow`, `continuous_mixedBracket_rpow_shift` — the Sobolev weight and its shifted copy are continuous in the velocity frequency.
- `aestronglyMeasurable_sobolevMulCoeff_fibre` — rescaling by `⟨k,η⟩^{q}` preserves fibrewise a.e.-strong measurability.
- `aestronglyMeasurable_shearPairingIntegrand_fibre` — **`hmeas` in the abstract**, for any paired field with measurable fibres.
- `aestronglyMeasurable_commTerm_fibre` — one `ℓ`-term of `Limit.commCoeff`, as a function of the velocity frequency.
- `aestronglyMeasurable_commCoeff_fibre` — the commutator field's fibres, given lattice summability of its own series.
- `aestronglyMeasurable_commCoeff_coeffMeasure` — **`hcommmeas` in the abstract**, against the product measure `coeffMeasure d d`.

## Mathematical role

Three of `Limit.CancelLicense`'s nine slots are measurability rather than size: `hmeas`, the
measurability half of `hIA`/`hIC`, and `hcommmeas`. None of them is an estimate and none sees the
field's decay: what they need is a.e.-strong measurability of each velocity fibre of the datum,
which the class supplies at every retained moment (`UnregProfileSolution.measFibre`; class members
in fact have continuous fibres). Everything else in the integrands is a finite sum, a translation of
the velocity frequency, or one of the two continuous symbols.

## Compatibility notes

**The one genuinely non-formal step is `hcommmeas`.** `Limit.commCoeff` is a `tsum`, and a
Banach-valued `tsum` is not measurable unconditionally at this Mathlib version — the disclosure
`Limit.aestronglyMeasurable_shearDot` records this for the shear. It *is* measurable given
summability of the lattice family, which the caller has from the same envelope that produces the
`h2` slot, and the fibres are then glued into the product form by
`CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`, whose bridge is
`MATH-coeffmeasure-fibrewise`.

## Interval and regime

Every real `t`, every `d`, every Sobolev order `q`, every lattice mode and every velocity
frequency; no decay, no size and no horizon is read anywhere in this module.

## Downstream users

`Limit/BareCancel/License.lean`.
