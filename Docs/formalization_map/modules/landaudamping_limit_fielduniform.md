---
module_path: LandauDamping/Limit/FieldUniform.lean
import_path: LandauDamping.Limit.FieldUniform
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:P15-bracket-split
    declaration: mode_bracket_split
    status: proved
  - label: eq:P15-field-concl
    declaration: fieldSumConst
    status: partial
    divergence: "the displayed constant of `eq:P15-field-concl` carries the exponent
      `2(P-d/2-1-N+gamma_W)`, whose sign is opposite to the one the source's own Step 3
      derives and under which the defining sum diverges; the Lean constant uses the derived
      exponent. It also carries an explicit factor `2^{gamma_W/2}`, because the source's step
      from `|W(k)| <= C_W|k|^{-1-gamma_W}` to `<k>^{-gamma_W}` runs the wrong way and the true
      punctured-lattice comparison is `<k> <= sqrt 2 |k|`. Finally the velocity-moment order
      `q` is a parameter constrained only by `d < 2q` rather than the source's fixed
      `p = d/2+1`, and the finiteness hypothesis is the sharp `d/2 < P + gamma_W - N`."
  - label: eq:P15-field-concl
    declaration: phaseSupSobolevNorm_barePullbackField_le
    status: partial
    divergence: "Step 4 of `lem:P15-field` in isolation: the hypothesis is an abstract mode-sum
      bound `sum_k <k>^N |E(k)_j| <= K` rather than `eq:P15-field-hyp`, and the constant is
      `(1+t)^N * (2 pi)^{-d/2} * K`; the `(2 pi)^{-d/2}` is this repository's `fourierMode`
      normalization, which the source's display suppresses. Composed with
      `bareFieldCoeff_mode_sum_le` this is `eq:P15-field-concl`."
tags:
  - landau-damping
  - p15
  - fourier
---

# `LandauDamping/Limit/FieldUniform.lean`

The constant of `lem:P15-field`, the bracket split its Step 1 is, and Step 4 — the passage from a
mode-sum bound to `W^{N,infty}_{z,v}`, with a constant carrying **no** `eps` and **no** horizon.

## Main definitions

- `fieldSumConst` — `C_{N,P}` of `eq:P15-field-concl`, with the derived exponent, the explicit
  punctured-lattice factor `2^{gamma_W/2}`, and the moment-to-sup constant `Csup d q 0 0 P`.

## Main theorems

- `latticeBracket_nonneg`, `one_le_latticeBracket`, `latticeNorm_le_latticeBracket` — the
  elementary comparisons, read off `mixedBracket` at the empty velocity leg.
- `fieldSumConst_def`, `fieldSumConst_pos`, `fieldSumConst_nonneg` — positivity of the constant,
  under `d < 2q` and the sharp finiteness `d/2 < P + gamma_W - N`.
- `jbr_le_mixedBracket` — the velocity leg of the split; the lattice leg is the landed
  `Background.latticeBracket_le_mixedBracket`.
- `mode_bracket_split` — `eq:P15-bracket-split`.
- `latticeNorm_rpow_neg_le` — `|k|^{-γ} ≤ 2^{γ/2}⟨k⟩^{-γ}` on the punctured lattice, the
  comparison the source's Step 3 needs and states backwards; built on the landed
  `Background.latticeBracket_le_sqrt_two_mul_latticeNorm`.
- `one_add_pow_le_two_pow_mul`, `latticeBracket_le_one_add_latticeNorm`, `summable_latticeBracket_rpow_mul` — the crude splitting that turns polynomial
  summability against `|k|^m` into summability against `<k>^N`.
- `norm_iteratedCoordDerivX_inverseFourierSeries_le` — the scalar half of Step 4.
- `phaseSupSobolevNorm_barePullbackField_le` — **Step 4**, `eq:P15-field-concl`'s conclusion from
  an abstract mode-sum bound.

## Mathematical role

`lem:P15-field` exists to replace `lem:P00-field-bound`, whose constant `C_{eps,N,T}` blows up as
`eps -> 0` because it is built from the Gaussian regularizer's own normalizing constant. Step 4 is
where that is visible: the `(1+t)^N` here is the free-transport chain-rule factor `t^{|beta_v|}`
and nothing else, and the datum enters only through the mode sum.

## Downstream users

`LandauDamping/Limit/FieldModeSum.lean` supplies the mode-sum hypothesis; the scattering and
damping layers consume the composition.

## Compatibility notes

Three elementary bracket comparisons this module first re-derived are the landed
`Background.latticeBracket_le_mixedBracket`, `Background.latticeBracket_le_sqrt_two_mul_latticeNorm`
and `Nonlinear.latticeBracket_rpow_le_mixedBracket_rpow`; the duplicates were removed when
`formalization_index.py check` reported them, which is the mechanism that finds pre-existing work
in this repository.

The termwise-differentiation engine is
`FieldTrace.contDiff_inverseFourierSeries` /
`FieldTrace.iteratedCoordDerivX_inverseFourierSeries_eq_tsum`, added to
`Base/FieldTrace/FieldBound/Termwise.lean` in the same commit: the landed
`field_component_contDiff` and `iteratedCoordDerivX_field_eq_tsum` route their summability through
`coeffMajorant`, which mentions `eps`, so an `eps`-free bound cannot use them.

The polynomial-summability class `forall m, Summable (‖c ·‖ · |·|^m)` is a hypothesis, not a
consequence: an `eps`-free coefficient family has only the polynomial decay its Sobolev order
gives. In the packet's own applications it is free, because the repaired regularizer's mode cutoff
`Pi_eps` has **finite** support in `k` (`FieldTrace.finite_support_Pieps`).

## Deferred tasks

None.
