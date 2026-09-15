---
module_path: LandauDamping/Book/Independent/SourceInverseSlice.lean
import_path: LandauDamping.Book.Independent.SourceInverseSlice
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
source: cleanLD.tex
---

# `LandauDamping/Book/Independent/SourceInverseSlice.lean`

## Main declarations

- `inverseVelSlice` — the literal velocity inverse integral in the independent convention.
- `inverseVelSliceL2Const`, `inverseVelSliceL2Const_ne_top` — the finite dimension-only dilation
  constant used by the quantitative mixed-synthesis estimate.
- `inverseVelSlice_eq_fourier` — its exact identification with Mathlib's forward Fourier integral
  at the frequency `-(2π)⁻¹ • v`.
- `memLp_inverseVelSlice` — `L¹ ∩ L²` coefficient data synthesize an `L²` velocity slice.
- `eLpNorm_fourierIntegral_eq`, `eLpNorm_inverseVelSlice_le` — integral-form Plancherel and the
  quantitative inverse-slice bound with the named dimension-only constant.
- `inversePhysicalMode`, `aestronglyMeasurable_inversePhysicalMode` — the single-mode physical
  synthesis term and joint measurability over physical points and the discrete lattice frequency.
- `eLpNorm_inversePhysicalMode_eq` — the exact spatial factor on the source box `(0,2π]^d`, whose
  mass is `(2π)^d`.
- `eLpNorm_comp_pos_smul_euclidean` — gives the exact `L²` scaling under positive Euclidean dilation.

## Mathematical role

This module supplies the normalization-sensitive velocity half of packet D's inverse mixed
synthesis. It uses the existing forward integral-form Plancherel agreement and proves every
`2π` factor by an explicit dilation identity.

## Remaining packet work

None.

## Main theorems

- `inverseVelSliceL2Const_pos` — Positivity of the inverse velocity slice constant.
