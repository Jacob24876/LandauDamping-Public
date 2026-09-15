---
module_path: LandauDamping/Base/FieldTrace/FieldBound/Termwise.lean
import_path: LandauDamping.Base.FieldTrace.FieldBound.Termwise
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - field-bound
  - termwise-differentiation
  - fourier-series
  - summability
  - d1-quarantine
  - landau-damping
---

# Termwise differentiation of the field Fourier series

P00A's `M010.e`. Eleven declarations, arriving with Phase 4 Stage 5 slice 8. **No P00A labels** --
`M010.e` is a step inside the proof of `prop:P00A-field-WNinf-x`, which `Assembly` carries, so this
page has no `alignment:` rows by construction.

## Main theorems

- `field_coeff_coordSummable` -- the field's coefficient family is summable against **every**
  polynomial weight `|k|^m`. `M010.c` compared with the `M010.d` majorant.
- `field_component_contDiff` -- **`M010.e.i`**, each scalar component `x -> E_eps[h](t,x)_j` is
  `C^N` for every `N : ENat`, via Mathlib's `contDiff_tsum`.
- `iteratedCoordDerivX_field_eq_tsum` -- **`M010.e.ii`**, the coordinate identity
  `d_x^beta E_j = sum_k Ehat_j . d_x^beta e_k`.
- `contDiff_inverseFourierSeries` -- the regularizer-free form of `M010.e.i`: a lattice Fourier
  series is `C^N` as soon as its coefficients are summable against every polynomial weight. Added
  for P15's `lem:P15-field` Step 4, whose constant must not mention `eps` and therefore cannot be
  routed through `coeffMajorant`.
- `iteratedCoordDerivX_inverseFourierSeries_eq_tsum` -- the regularizer-free form of `M010.e.ii`,
  at an arbitrary coefficient family in the same summability class.

Eight helpers are `private`:

- `norm_I_mul_intCast_pow_le` -- `||(i k_j)^n|| <= |k|^n`.
- `norm_listProd_factor_le` -- the same for the list product over a set of axes.
- `coordSummable_mul` -- the summability class is closed under multiplying the coefficient by
  anything bounded by `|k|^M`.
- `coordDerivX_const_mul_fourierMode` -- one coordinate derivative of a scaled mode.
- `coordDerivX_tsum_fourierMode` -- the single coordinate step through the `tsum`.
- `coordDerivX_iterate_tsum_fourierMode` -- `n` steps along one axis.
- `foldr_coordDerivX_tsum_fourierMode` -- the fold over all axes.
- `fieldFrechetMajorant_nonneg` -- needed at the `k = 0` term of `contDiff_tsum`'s hypothesis.

## Why the hypothesis is a class and not a statement

The coordinate identity is proved one axis at a time, and each step multiplies the coefficient
family by `(i k_j)^{beta_j}`. A single summability hypothesis on the coefficients would therefore
not survive its own induction. What does survive is

    for all m, Summable (k -> ||c k|| . |k|^m)

-- summable against every polynomial weight -- because multiplication by a factor bounded by
`|k|^M` shifts `m` to `M + m` and lands back inside (`coordSummable_mul`). That closure property is
the entire reason the class is stated with a `forall m` rather than at the one weight the
statement seems to need.

## Two mechanisms, not one

| deliverable | mechanism | what it gives |
|---|---|---|
| `M010.e.i` | `contDiff_tsum` + `fieldFrechetMajorant` | `E_j` is smooth; **not** what its derivative is |
| `M010.e.ii` | induction along the fold + `fderiv_tsum_apply` | the derivative's **value**; presupposes differentiability |

Neither implies the other cheaply, and the assembly needs both -- the first so that a continuous
linear map may be commuted through the derivative (that is `iteratedCoordDerivX_clm`'s hypothesis),
the second because the bound is proved by estimating the series modewise. This is why `M010.d`
ships **two** majorants with different normalizations.

## Migration notes

- **`|k| = latticeNorm k`** throughout, in place of `Real.sqrt (latticeFreqSq k)`.
- **`positivity` is not used near `latticeNorm k ^ m`.** The source discharges the nonnegativity
  side goals of `Summable.of_nonneg_of_le` with `positivity`, which works there because
  `Real.sqrt _ ^ m` is transparent to it. After the re-typing the base is an opaque real raised to
  an arbitrary power and `positivity` fails; every such goal is supplied from `latticeNorm_nonneg`.
  **Second occurrence of this hazard** -- slice 7's `L4` was the first, and it is worth expecting a
  third.
- **`field_coeff_coordSummable` is public, `private` in the source.** The source keeps `FieldBound`
  as a single 1,498-line file, so `M013`'s `field_sub` can see it; the blueprint's module split puts
  `field_sub` in `Assembly`, which genuinely needs this fact. A visibility widening forced by the
  split, with no change of statement.
- **`ModeDerivatives.coordDerivX_const_mul` lost its `private`** for the same reason:
  `coordDerivX_const_mul_fourierMode` differentiates `c . e_k` and the linearity step now crosses a
  file boundary. The promotion-ledger note against `M4` is updated accordingly.
- **`ContDiff R inf`, not `ContDiff R top`.** The source's `(top : ENat)` *is* `inf` under the
  coercion into `WithTop ENat`, so the statements agree; but `inf < omega` there, so the `.of_le`
  steps the source closes with `le_top` need `exact_mod_cast le_top` here. Three occurrences.

## Downstream users

`Assembly` entirely: `field_component_contDiff` gives both `field_contDiff` and the smoothness
hypothesis inside `field_WNinf_bound`, `iteratedCoordDerivX_field_eq_tsum` is the identity that
bound estimates, and `field_coeff_coordSummable` splits the series in `M013`'s `field_sub`.

## Compatibility notes

- Imports `Mathlib` and slice 7's `ModeBounds` (which transitively brings the rest).
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 725-1007 at
  TestProject tag `phase4-reference` (`d806e17`), modulo the deviations above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Not a promotion candidate**: every public statement mentions `field` or `fieldCoeff`. The three
  norm/summability helpers are general but too small to be worth a cross-repository trip on their
  own; if `M4` ever moves, `coordSummable_mul` could ride along.
