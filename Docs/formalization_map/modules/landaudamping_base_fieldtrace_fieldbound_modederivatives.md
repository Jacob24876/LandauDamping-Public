---
module_path: LandauDamping/Base/FieldTrace/FieldBound/ModeDerivatives.lean
import_path: LandauDamping.Base.FieldTrace.FieldBound.ModeDerivatives
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - field-bound
  - fourier-mode
  - coordinate-derivative
  - frechet-derivative
  - sup-norm
  - d1-quarantine
  - landau-damping
---

# Derivatives of a single Fourier mode

P00A's `M010.a`/`M010.b`. Fifteen declarations, arriving with Phase 4 Stage 5 slice 7. Everything
the field series needs about **one** term; the series itself is slice 8. **No P00A labels** -- the
packet's per-mode facts appear inside the proof of `prop:P00A-field-WNinf-x` and carry no labels of
their own, so this page has no `alignment:` rows by construction.

## Main definitions

- `Cdim` -- the dimension constant `sqrt d`.
- `Cdim_nonneg` -- its positivity fact.
- `realDotCLM` -- the frequency functional `x -> k . x` as a continuous linear map `X d ->L[R] R`.
- `realDotCLMC` -- its complexification, an `abbrev`.

## Main theorems

- `realDotCLM_apply`, `mixedIntRealDot_single`, `realDotCLM_single` -- the functional's value, and
  the fact that testing it against `Pi.single j 1` returns `k_j`.
- `norm_realDotCLM_le` -- `‖L_k‖ <= Cdim d * latticeNorm k`.
- `norm_fourierMode` -- the mode has constant modulus `(2 pi)^{-d/2}`.
- `fourierMode_contDiff`, `fourierMode_differentiable` -- smoothness.
- `hasFDerivAt_fourierMode` -- the Frechet derivative in closed form.
- `coordDerivX_fourierMode` -- **`M010.a.2`**, the single coordinate derivative pulls down `i k_j`.
- `iteratedCoordDerivX_fourierMode` -- **`M010.a.3`**, the exact closed form
  `d_x^beta e_k = (prod_j (i k_j)^{beta_j}) e_k`.
- `abs_intCast_le_latticeNorm` -- `|k_j| <= |k|`.
- `norm_iteratedCoordDerivX_fourierMode_le` -- **`M010.a.4`**, the coordinate bound, uniform in `x`.
- `norm_iteratedFDeriv_fourierMode_le` -- **`M010.b`**, the Frechet bound, uniform in `x`.
- `realDotCLMC_apply` -- the complexified functional's value.
- `coordDerivX_const_mul` -- linearity of `coordDerivX` in a constant complex factor. **Public
  since slice 8**, which differentiates a constant multiple of a mode in `Termwise` and so needs
  this across a file boundary; it was `private` when the module landed.

Four helpers are `private`:

- `coordDerivX_iterate_fourierMode` -- `n` derivatives along one axis pull down `(i k_j)^n`.
- `foldr_coordDerivX_fourierMode` -- the fold over axes produces the running product.
- `iteratedDeriv_expChar` -- `(d/dt)^m e^{it} = i^m e^{it}` on `R`.
- `norm_iteratedFDeriv_expChar` -- that derivative has unit norm.

## The two bounds are not redundant, and the difference is the sup norm

| bound | shape | consumer |
|---|---|---|
| `M010.a.4`, coordinate | `(2 pi)^{-d/2} \|k\|^{\|beta\|}` | the `W^{N,inf}` statement |
| `M010.b`, Frechet | `(2 pi)^{-d/2} (sqrt d \|k\|)^m` | Mathlib's `contDiff_tsum` |

The Frechet bound pays a factor `sqrt d` **per order** that the coordinate bound does not, and this
is not an artefact of the proof. On the sup-normed `X d` the functional `x -> k . x` genuinely has
operator norm `sum_j |k_j|`, which exceeds `|k|`; a Frechet derivative is tested against the whole
unit ball, a coordinate derivative against one axis. The constant is honest and is carried to the
end of slice 8.

## The source's one refused dependency, and why the refusal survives

The source proves `coordDerivX_fourierMode` by citing
`FourierModeCalculus.hasDerivAt_fourierMode_coordinate` -- and `FourierModeCalculus` is one of the
two modules (548 lines together with `PeriodicBoxOrthogonality`) that slice 1 **declined to port**
as a duplicate periodic-Fourier layer.

**Slice 1's docstring overstated its check.** It said the two modules are unported "and nothing in
`FieldTrace` needs them (checked: no reference anywhere in the block)". There is exactly one
reference, at `FieldBound.lean:255`, this one; the check behind that parenthesis had been run
against the *periodicity* and *orthogonality* consumers and did not cover it. The sentence is
corrected in `Base/FieldTrace/Field.lean`, and this is the fourth Phase-4 defect found by *opening*
a claim's referent rather than re-reading the claim.

**The refusal itself stands, because the dependency is not needed.** The Frechet derivative is
`(e_k(x) . i) . (ofRealCLM o L_k)` by `HasFDerivAt.const_mul` then `.cexp`, and `coordDerivX` is
that applied to `Pi.single j 1`, where `L_k (Pi.single j 1) = k_j`. **Two `have`s replace a
250-line module.** The source routed through a one-dimensional line derivative because its
`FourierModes` layer already had the line-derivative lemma, not because the Frechet route is harder.

## Migration notes

- **`realDotCLM` is hoisted to the top of the file.** The source introduces it only in `M010.b`,
  where the operator-norm bound needs it. Hoisting it makes `fourierMode` literally
  `e^{i (realDotCLM k)}` up to a constant, which turns both the smoothness proof and the derivative
  into one-line compositions; the source's `fourierMode_contDiff` instead differentiates a
  hand-rolled `Finset.sum`.
- **`fourierModeNormalization_nonneg` is not re-proved.** Slice 1 relocated it out of the source's
  `private` copy in this file to sit next to its definition in `Base/FieldTrace/Field.lean`.
- **`ContDiff R inf`, not `ContDiff R top`.** In current Mathlib `top : WithTop ENat` is `omega`
  (analyticity), strictly stronger than the `C^inf` the source's docstring claims. The character is
  in fact analytic, but stating `inf` keeps the file honest about what is used and matches the rest
  of the block. `top` survives in one internal place, for the character on `R`, purely as a
  convenience for `le_top`.
- **`|k| = latticeNorm k`** throughout. `abs_intCast_le_latticeNorm` is the re-typed
  `abs_intCast_le_sqrt_latticeFreqSq`.
- `mixedIntRealDot_single` is a fact about slice 1's definition and would sit naturally in
  `Base/FieldTrace/Field.lean`; it is here because this is its only consumer.

## Downstream users

`ModeBounds` uses `Cdim` and `abs_intCast_le_latticeNorm`. Slice 8's `Termwise` uses the two
uniform bounds -- the Frechet one for `contDiff_tsum`, the coordinate one for
`fderiv_tsum_apply` -- and `iteratedCoordDerivX_fourierMode` for the closed form of each term.

## Compatibility notes

- Imports `Mathlib`, `Base/CoordSobolev` and `Base/FieldTrace/Field`.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 187-473 at
  TestProject tag `phase4-reference` (`d806e17`), modulo the deviations above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`coordDerivX_const_mul` belongs with `Base/CoordSobolev.lean`** on promotion -- it is a general
  linearity fact about `coordDerivX` with no mode content. Left here rather than editing a module
  already written to the promotion standard mid-stage; noted in the promotion ledger against entry
  `M4`. Slice 8 dropped its `private` (a second file needs it) but did not move it.
- The rest of the file is mode-specific and is **not** a promotion candidate.
