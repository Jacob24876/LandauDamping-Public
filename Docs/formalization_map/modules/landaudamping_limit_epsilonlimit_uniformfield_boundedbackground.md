---
module_path: LandauDamping/Limit/EpsilonLimit/UniformField/BoundedBackground.lean
import_path: LandauDamping.Limit.EpsilonLimit.UniformField.BoundedBackground
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_uniform_fieldCoeff_bound_of_classes_bounded_background
    status: partial
    divergence: "The regularized electric-field clause at positive epsilon, with the same
      analytic licences and almost-everywhere time conclusion as
      exists_uniform_fieldCoeff_bound_of_classes. This bounded-family variant assumes an explicit
      uniform upper bound ThetaCap on bgThetaZero and chooses its threshold and field constant
      from that cap; the passage to epsilon zero remains downstream."
tags:
  - field
  - epsilon-limit
  - epsilon-uniform
  - bounded-background
---

# Uniform field bound under a common background cap

## Main theorems

- `boundedBackgroundClosureConst`, `boundedBackgroundClosureConst_spec` — a canonical numeric
  closure constant and its full uniform specification, chosen without a kernel or equilibrium.
- `boundedBackgroundFieldConst`, `boundedBackgroundFieldConst_nonneg`, `boundedBackgroundFieldConst_spec` — a canonical numeric field constant, its nonnegativity, and its uniform field-square specification.
- `boundedBackgroundThreshold`, `boundedBackgroundThreshold_pos`, `boundedBackgroundRhoCap`, `boundedBackgroundRhoCap_nonneg`, `boundedBackgroundEnergyCap`, `boundedBackgroundEnergyCap_nonneg` — the threshold and quantitative caps expressed only through numeric equilibrium bounds.
- `boundedBackgroundPinnedField`, `boundedBackgroundPinnedFieldDefault` — the corresponding field constant with canonical cap proofs.
- `exists_uniform_fieldCoeff_bound_of_classes_bounded_background_pinned` — the bounded-background producer with equalities identifying both returned witnesses.
- `exists_uniform_fieldCoeff_bound_of_classes_bounded_background` — given
  `bgThetaZero P f0 <= ThetaCap`, chooses one threshold and one field constant from `ThetaCap`
  before the initial datum, then supplies the regularized profile family and the weighted field
  estimate at every admissible scale and datum.

## Mathematical role

Monotonicity of `Background.Cstar`, `KEnerAt`, and `epsStarAt` transfers the original field supplier
to a class of equilibria with a common background cap. The bootstrap conclusion still records the
actual equilibrium energy constant, while the field constant is computed from the cap.
