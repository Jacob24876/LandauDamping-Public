---
module_path: LandauDamping/Limit/DatumBridge/GaussianDatum.lean
import_path: LandauDamping.Limit.DatumBridge.GaussianDatum
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - datum-bridge
  - non-vacuity
  - gaussian
---

# A nondegenerate physical initial datum

## Main definitions

- `gaussianPhysDatum` — the witness: the inverse velocity dilation of the repository's scaled
  Gaussian Schwartz witness, read as a perturbation constant in the position.
- `gaussianPhysBudget` — its budget, namely its own zero-mode moment sum.

## Main theorems

- `sobolevGevreyWeight_zeroMode_le_exp` — **the one estimate**: at the zero mode the
  Sobolev–Gevrey weight is dominated by an analytic weight,
  `⟨ξ⟩^r e^{λ⟨ξ⟩^s} ≤ e^{λ}e^{(r+λ)‖ξ‖}`.
- `physCompetitorFamily_gaussianPhysDatum` — the witness's coefficient family is the landed
  `Limit.scaledGaussianMomentFamily`.
- `gaussianPhysBudget_mono`, `continuous_gaussianMomentFamily_fibre`, `integrable_weightSq_gaussianPhysDatum`, `physicalDatumModeSum_gaussianPhysDatum_le` — the structure's fields.
- `physicalInitialDatum_gaussian` — **the datum hypothesis at a nonzero perturbation**, at every
  weight order `r ≥ 2d+2`, radius `λ ≥ 0` and exponent `s ≤ 1`.
- `physCompetitorFamily_gaussianPhysDatum_ne_zero` — the witness is not the zero datum.
- `exists_nondegenerate_physicalInitialDatum` — **the vacuity risk on the datum bridge, closed**;
  the datum-side twin of `Limit.exists_nondegenerate_analyticMomentDatum`. It formalizes no part
  of `thm:MV` — it is an inhabitation statement about this repository's own datum class — so it
  carries no `alignment:` row.

## Mathematical role

`Limit.physicalInitialDatum_zero` inhabits `Limit.PhysicalInitialDatum` at `h_in = 0`, which is
exactly the strength of the landed `Limit.initialClass_zero`. This module supplies a **nonzero**
witness, so `Limit.momentData_of_physical`, `Limit.gevData_of_physical` and
`Limit.initialClassAt_datumRadius_of_physical` are known to be reached at a genuine datum.

Two landed identities do all the work: `Limit.physCompetitorFamily_schwartz` sends a velocity-only
profile to `Limit.analyticMomentFamilyOfSchwartz` of its dilate, and
`Limit.velocityDilate_velocityDilateInv` undoes the dilation, so the witness's coefficient family
is the landed scaled Gaussian family and every bound already proved for it applies unchanged — in
particular `Limit.integrable_analyticWeight_sq_gaussianMomentFamily`.

## Compatibility notes

The witness is **spatially homogeneous**, so it settles non-vacuity but is not a witness for
anything needing a nonzero lattice mode; and its velocity integral is nonzero, so it does not meet
the source's separate mean-zero conjunct. Both are recorded on the closing note of
`MATH-R10-datum-physical-nondegenerate`.
