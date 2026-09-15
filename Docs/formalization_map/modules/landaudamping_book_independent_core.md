---
module_path: LandauDamping/Book/Independent/Core.lean
import_path: LandauDamping.Book.Independent.Core
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: IsClassicalVlasovSolution
    status: partial
    divergence: "`cleanLD.tex`'s preceding classical-solution definition, which has no source label,
      is written in Mathlib primitives. The constant background is omitted from the coefficient
      identity because its zero mode is annihilated by the spatial frequency; convolution is stated
      through Fourier coefficients rather than a measure-theoretic torus convolution."
tags:
  - independent-comparator
  - mathlib-only
  - vlasov
---

# Independent physical and Fourier vocabulary

## Main definitions

- `posChar`, `velChar` — the position and velocity characters.
- `IsVelSynthesis`, `IsMixedSynthesis`, `IsTorusSynthesis` — synthesis identities for velocity, mixed, and torus coefficients.
- `IsMomentSynthesis`, `IsVelMomentSynthesis` — synthesis identities for velocity-moment families.
- `Periodic2Pi`, `HasZeroTotalMass` — the box and total-mass conditions.
- `IsClassicalVlasovSolution` — the independent classical Vlasov solution predicate.
- `transportProfile` — the free-transport profile.
- `fieldGevNormVec` — the vector field Gevrey norm.

## Main theorems

- `norm_posChar`, `norm_velChar` — both characters have norm one.
- `fieldGevNormVec_nonneg` — the vector field norm is nonnegative.

## Mathematical role

This Mathlib-only vocabulary is shared by the independent theorem statement, source datum, and
physical uniqueness class. Factoring it here prevents those lower-level carriers from importing
the final statement proposition.

## Deferred tasks

None.
