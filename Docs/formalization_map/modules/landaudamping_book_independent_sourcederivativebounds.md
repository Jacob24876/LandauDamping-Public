---
module_path: LandauDamping/Book/Independent/SourceDerivativeBounds.lean
import_path: LandauDamping.Book.Independent.SourceDerivativeBounds
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - landau-damping
  - independent-statement
  - source-regularity
  - fourier
---

# `LandauDamping/Book/Independent/SourceDerivativeBounds.lean`

## Main definitions

- `mixedFreqEmbed`, `mixedCoeffExtend`, `mixedFreqMeasure` — realize mixed lattice and velocity
  frequencies in one finite-dimensional real frequency space.
- `sourceSynthesisPairing`, `mixedFourierIntegral` — encode the independent source synthesis as a
  Mathlib vector Fourier integral with the required character normalization.

## Main theorems

- `norm_iteratedFDeriv_fourierIntegral_le_moment` — bounds every Fourier-integral derivative by
  its polynomial frequency moment.
- `measurableEmbedding_mixedFreqEmbed`, `mixedCoeffExtend_embed`, `aestronglyMeasurable_mixedCoeffExtend`, `norm_mixedFreqEmbed_le`, `integrable_mixedCoeffExtend_moment`, `integral_mixedFreqMeasure` — transport measurability, moments, and integration through the frequency embedding.
- `fourierChar_sourceSynthesisPairing`, `mixedFourierIntegral_eq_tsum` — prove the exact character
  algebra and Fubini reconstruction identity.
- `SourceDatum.contDiff_bounded` — gives a single uniform physical derivative bound at every order.
- `injective_latticeToEuclidean` — records injectivity of the lattice embedding used by the mixed-frequency measure.
- `integrable_coeff_mul_chars` — supplies the integrability needed for the exact character reconstruction integral.

## Source correspondence

No `alignment:` row is claimed. These are analytic bridge lemmas for the source approximation,
rather than independently labelled source statements.

## Deferred tasks

None.
