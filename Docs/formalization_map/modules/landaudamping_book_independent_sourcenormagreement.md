---
module_path: LandauDamping/Book/Independent/SourceNormAgreement.lean
import_path: LandauDamping.Book.Independent.SourceNormAgreement
namespace: LandauDamping.IndepMV
dependency_layer: HarmonicAnalysis
status: production
tags:
  - source-data
  - normalization
---

# Source norm agreement

## Main definitions

- `signedRetainedSource` — multiply retained source coefficients by the velocity-moment sign, and extend by zero outside the retained range.

## Main theorems

- `gevWeight_eq_sobolevGevreyWeight` — equality of the independent and internal Gevrey weights at polynomial order zero.
- `weightedCoeffSq_eq_sourceEnergy` — exact equality of extended-real energies, before taking real square roots.
- `signedRetainedSource_apply` — retained-index evaluation.
- `norm_signedRetainedSource` — signs have unit modulus.
- `SourceDatum.aestronglyMeasurable_signedRetainedSource` — measurable zero extension at every index.
- `weightedCoeffSq_signedRetainedSource` — signs preserve weighted energy.
- `SourceDatum.weightedCoeffSq_signedRetainedSource_ne_top` — finite retained weighted energy.
- `SourceDatum.sum_sqrt_weightedCoeffSq_signedRetainedSource` — exact source-size agreement, with no additional spatial normalization factor.

## Mathematical role

These are exact helpers for the approved finite-source construction. No hypothesis is imposed on source coefficients outside the retained range. The zero extension is algebraic bookkeeping, not a claim about higher physical moments.

## Downstream users

Source approximation estimates and the public small-data threshold.

## Deferred tasks

None within this module.
