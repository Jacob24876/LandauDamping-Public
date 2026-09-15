---
module_path: LandauDamping/Book/Independent/FiniteSynthesisDerivatives.lean
import_path: LandauDamping.Book.Independent.FiniteSynthesisDerivatives
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - source-data
  - derivatives
  - lp
---

# Finite synthesis derivative infrastructure

## Main definitions

- `PhysicalPhaseSpace`, `physicalPhaseBasis` — the actual product-norm physical space and a fixed finite basis.

## Main theorems

- `fixedDirectionGevreyAbsorbConst`, `fixedDirectionGevreyAbsorbConst_nonneg` — the explicit polynomial-exponential absorption cost at half radius.
- `ennMixedL2_fixedDirectionDerivCoeff_le`, `tendsto_ennMixedL2_fixedDirectionDerivCoeff` — quantitative preservation of weighted coefficient convergence by fixed-direction derivative multipliers.

- `physicalDerivativeNorm_le_basisNormSum` — fixed-basis evaluations control the norm of every physical multilinear derivative.
- `FiniteGevreyCoeff.of_norm_le_poly_mul` — a measurable coefficient bounded by a nonnegative
  constant times a polynomial frequency multiplier of a finite Gevrey coefficient has finite
  weighted `L²` energy after losing half the positive radius.
- `fixedDirectionDerivCoeff`, `norm_fixedDirectionDerivCoeff_le`,
  `FiniteGevreyCoeff.fixedDirectionDerivCoeff` — the exact fixed-direction Fourier multiplier,
  its polynomial frequency bound, and its finite half-radius Gevrey energy.
- `iteratedFDeriv_mixedFourierIntegral_apply`,
  `isMixedSynthesis_iteratedFDeriv_synth_fixedDirections` — Mathlib's iterated Fourier derivative
  formula transported through the mixed-frequency measure and the source synthesis normalization.

## Mathematical role

These bounds permit componentwise scalar Plancherel estimates to lift to `L²` control of the full
multilinear values of iterated Fréchet derivatives.

## Downstream users

The finite Gevrey synthesis derivative theorem and constructed physical-class membership.

## Deferred tasks

None.

## Main theorems

- `bracket_eq_mixedBracket_deriv` — Identifies the independent bracket for derivative estimates.
- `FiniteGevreyCoeff.fixedDirectionDerivCoeff` — Coefficient multiplier for a fixed physical derivative.
- `isMixedSynthesis_iteratedFDeriv_synth_fixedDirections` — Synthesizes iterated derivatives evaluated at fixed directions.
