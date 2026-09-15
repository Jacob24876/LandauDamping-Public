---
module_path: LandauDamping/Limit/Existence/FiniteMode.lean
import_path: LandauDamping.Limit.Existence.FiniteMode
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-Smap
    declaration: regQuadComm_of_reg_field
    status: partial
    divergence: "Not the label's own `X_*` norm bound. What is proved is the term-by-term
      differentiation license `hcomm` that the landed `Limit.iteratedCoordDerivX_regQuad` and
      `Limit.isVelocityMomentFamily_regQuadMoment` carry as an undischarged hypothesis: at every
      `eps > 0` the shear's lattice sum is FINITE (`Pi_eps` is a sharp cutoff), so the interchange
      is linearity of `iteratedCoordDerivX` over a `Finset.sum` rather than differentiation of an
      infinite series. Register entry `MATH-P10-shear-momentderiv` is restated, not closed: the
      unregularized side (`bareFieldCoeff`, `Limit/Profile/Unreg.lean`) is untouched."
  - label: lem:P00-Smap
    declaration: gradVComm_of_reg_field
    status: partial
    divergence: "Same scope as the row above: the identification
      `d_eta^alpha (F_eps[b]. (grad_v f^0)_0) = i^{|alpha|} F_eps[b].(grad_v f^0)_alpha` at the
      REGULARIZED field only, not the label's `X_*` bound."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - finite-mode
---

# `LandauDamping/Limit/Existence/FiniteMode.lean`

P20 Layer A: the **finite-mode toolkit** for the regularized field, and the single measurement that
repriced the whole packet.

`FieldTrace.Pieps eps k = if latticeNorm k <= eps^{-1} then 1 else 0` is a *sharp* cutoff, so
`FieldTrace.finite_support_Pieps` says its support is finite. `Jeps` carries `Pieps eps k` as an
outer factor, `densityTrace` is `Jeps` at `eta = t.k`, and `fieldCoeff` carries `densityTrace`.
**Therefore the regularized field coefficient vanishes off a finite set of lattice modes**, and
every shear product against it is a finite sum.

## Main theorems

- `fieldCoeff_eq_zero_of_Pieps` — the regularized field coefficient vanishes wherever the mode
  cutoff does, for every component, datum and time.
- `finite_support_fieldCoeff` — the field's mode support is finite, being a subset of `Pi_eps`'s.
- `shearSummable_reg` — **every shear against the regularized field is lattice-summable, with no
  hypothesis beyond `0 < eps`.** This discharges the `hshear`/`hshearG`/`hshearD` slot of all three
  landed Layer-D closure statements at every Picard iterate.
- `summable_shearTerm_reg` — the `j`-summed form, which is the shape
  `Limit/Profile/Algebra.lean`'s telescopes ask for.
- `shearDot_reg_eq_finsetSum` — the shear against the regularized field **is** a `Finset` sum over
  `Pi_eps`'s support, with the `Finset` independent of the component, the frequency and the sheared
  family.
- `iteratedCoordDerivX_finset_sum` — `d_x^alpha` is additive over a `Finset` sum of `C^infty`
  summands. **Absent from both repositories**; a promotion candidate in
  `PROM-P10-coordderiv-linear`'s batch. It cannot move to `AnalysisBase` as things stand, because
  `CoordSobolev.iteratedCoordDerivX` is declared in this repository.
- `xToEuclidean_add_euclideanToX`, `contDiff_shift_fibre`, `iteratedCoordDerivX_shift_fibre` — the
  three re-chartings of the shear's shift `eta - t.l` into a translation inside `Geometry.X d`.
- `iteratedCoordDerivX_shearDot_reg` — the general term-by-term differentiation statement at a
  finitely supported field: item 6 applied twice (over the mode support and over `Fin d`), with
  `Limit.iteratedCoordDerivX_complex_const_mul` taking the field coefficient out of each summand.
- `regQuadComm_of_reg_field` — that statement at `D_t S_eps b_0`, i.e. **exactly the `hcomm`
  hypothesis** of `Limit.isVelocityMomentFamily_regQuadMoment` and
  `Limit.iteratedCoordDerivX_regQuad`.
- `gradVComm_of_reg_field` — the background term's `alpha`-th velocity moment, identified.

## Mathematical role

The two obligations this module removes were the packet's two largest unpriced items.
`MATH-P18-shearsummable-reg` routed `ShearSummable` at the iterates through an `l^1_k`-plus-
fibrewise-`L^2` argument that "is not the one the norm estimates already run"; the finite-support
route needs no estimate at all. `MATH-P10-shear-momentderiv` recorded `GATE-E`'s interchange as a
standing license; at `eps > 0` it is a theorem.

## Downstream users

Everything else under `Limit/Existence/`. `shearDot_reg_eq_finsetSum` is the form every envelope
estimate runs on.

## Compatibility notes

- ⚠ **Do not route any of this through `bareFieldCoeff`.** `Limit.fieldCoeff_eq_bareFieldCoeff` is
  `rfl` at `bareFieldCoeff W (Jeps eps a) t`, so the two spellings are interconvertible for free —
  but the finite support is a property of `Pi_eps`, i.e. of the *regularized* field only. A proof
  that slips into the bare spelling loses it silently and will look like it needs
  `MATH-P18-shearsummable-reg`.
- The `ContDiff` hypotheses of items 7 and 8 are standing data in this development (they are the
  `S3RegX` bundle's content) and are genuinely needed rather than cosmetic, because
  `CoordSobolev.iteratedCoordDerivX` is total.

## Deferred tasks

`MATH-P18-shearsummable-reg` (restated to the unregularized side), `MATH-P10-shear-momentderiv`
(restated to the unregularized side), `PROM-P10-coordderiv-linear` (extended with
`iteratedCoordDerivX_finset_sum`).
