---
module_path: LandauDamping/RegularizedVP/Concrete/FieldSpace.lean
import_path: LandauDamping.RegularizedVP.Concrete.FieldSpace
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00-reg-vp-gwp
alignment:
  - label: def:P00-Xast
    declaration: PhaseSupW
    status: partial
    divergence: the source's `W^{N,∞}_{z,v}` is the space of functions with `N` bounded
      derivatives, whereas `PhaseSupW d N` additionally requires `C^∞` smoothness, because the
      repository's coordinate derivative is a junk-tolerant `fderiv` for which the triangle
      inequality of `phaseSupSobolevNorm` fails on non-differentiable elements.
tags:
  - field-space
  - sup-norm
  - phase-space
  - normed-space
  - regularized-vlasov-poisson
---

# `W^{N,inf}_{z,v}` as a concrete `C`-normed space

Blueprint item 9 of `_formalization/p16_regularized_bundle_instantiation.blueprint.md`, Layer B.
The field-space parameter `W` of `RegularizedVP.ImportedRegularizedEstimates` is an abstract
`NormedAddCommGroup` plus `NormedSpace C`, and nothing in either repository bundled the source's
`W^{N,inf}_{z,v}` as one: `CoordSobolev.phaseSupSobolevNorm` is an `ENNReal`-valued functional on
the **raw** type `X d -> X d -> (Fin d -> C)`. This module cuts out the subtype on which it is a
norm and proves it is one, so that `W` can be instantiated at it.

## Main definitions

- `PhaseSupW` — the carrier: a structure over `toFun : X d -> X d -> (Fin d -> C)` with a `smooth`
  field (joint `C^inf` regularity of the uncurried function) and a `finite` field
  (`phaseSupSobolevNorm N toFun != top`).
- `normAux` — the `W^{N,inf}_{z,v}` norm bundled as an `AddGroupNorm (PhaseSupW d N)`, namely
  `(phaseSupSobolevNorm N a.toFun).toReal`.
- `instZero`, `instAdd`, `instNeg`, `instSMul` — the componentwise operations, each with its two
  closure obligations discharged.
- `instAddCommGroup`, `instModule` — the `C`-module structure.
- `instNormedAddCommGroup`, `instNormedSpace` — **the two instances the bundle's `W` parameter
  requires**, built from `normAux` through `AddGroupNorm.toNormedAddCommGroup`.

## Main theorems

- `ext`, `toFun_injective` — a `PhaseSupW` is determined by its underlying function, the other two
  fields being propositions.
- `contDiff_uncurry` — the `smooth` field in the `Function.uncurry` spelling that
  `Base/CoordSobolev/Linearity.lean` states its linearity lemmas in; the same term.
- `zero_toFun`, `add_toFun`, `neg_toFun`, `smul_toFun` — the four `rfl` display lemmas for the
  componentwise operations.
- `norm_def` — `‖a‖ = (phaseSupSobolevNorm N a.toFun).toReal`, by `rfl`.
- `norm_nonneg` — nonnegativity, read off `ENNReal.toReal_nonneg`.
- `norm_smul` — absolute homogeneity as an **equality**, which is what `instNormedSpace` needs.
- `norm_apply_le` — **the pointwise bound assumption `A4` runs on** (blueprint item 11):
  `‖a.toFun z v j‖ <= ‖a‖` for every phase-space point and every vector component.

## Mathematical role

The carrier must require smoothness, not only finiteness, and this is the module's one divergence
from the source. `iteratedPhaseDeriv` is built from `CoordSobolev.coordDerivX`, i.e. from `fderiv`,
which returns the junk value `0` at a non-differentiable point; so
`iteratedPhaseDeriv a b (g + h)` is not `iteratedPhaseDeriv a b g + iteratedPhaseDeriv a b h` in
general, and the triangle inequality for `phaseSupSobolevNorm` fails on non-differentiable
elements. Without the `smooth` field there is no norm to bundle.

The narrowing costs nothing where the space is used. For `eps > 0` the concrete field is a finite
trigonometric polynomial -- `FieldTrace.Pieps eps k = if latticeNorm k <= eps^{-1} then 1 else 0`
has finite support (`FieldTrace.finite_support_Pieps`), and `fieldCoeff` carries `Pieps` as a
factor -- hence `C^inf`, bounded, and of finite `phaseSupSobolevNorm` at every order. That is why
the `W^{N,inf}` membership of the concrete field (blueprint item 22) is free rather than frontier
work.

`norm_apply_le` is the only property of `W` that assumption `A4` of `ass:P00B-imported-estimates`
consumes: the tame product `prodLow a b` is built pointwise as `sum_j a(z,v)_j * b_j(p)`, and the
`Lp` membership plus the `CP`-constant bound are both read off this one inequality. Its two steps
are `norm_le_pi_norm` (the sup norm on `Fin d -> C` dominates each component) and
`ENNReal.toReal_mono` under the carrier's own `finite` field, applied to
`CoordSobolev.apply_le_phaseSupSobolevNorm` -- the `a = b = 0` term of the supremum, which takes no
derivative and so needs no smoothness at all.

## Downstream users

- Blueprint items 19-21 (`RegularizedVP/Concrete/Product.lean`) — `prodLowConcrete` and its
  continuous-bilinear-map bundling, which need `instNormedAddCommGroup`, `instNormedSpace` and
  `norm_apply_le`.
- Blueprint items 22-24 (`RegularizedVP/Concrete/Field.lean`) — `FepsConcrete`, whose value is a
  `PhaseSupW d N`.
- Blueprint item 25 (`RegularizedVP/Concrete/Assemble.lean`) — the `W` parameter of
  `ImportedRegularizedEstimates`.

## Compatibility notes

- **The cited label was resolved, not read.** `def:P00-Xast`
  (`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex:132`) is the definition of the *carrier*
  `X_*` via `eq:P00-Xnorm`; it is where the source **names** `W^{m,inf}_{z,v}`, in its closing
  sentence ("Since `M >> d`, the embedding `X_* -> W^{m,inf}_{z,v}` holds for `m` up to a fixed
  order"), and the source gives that space no separate definition anywhere -- it uses the standard
  notation. So the `alignment:` row below is a row against the place the space is introduced, not
  against a displayed definition, and the "space of functions with `N` bounded derivatives" in the
  divergence is that standard reading. The statement that *measures* in this norm is
  `lem:P00-field-bound` / `eq:P00-field-bound` (`:148`), which is blueprint item 23 and lands
  elsewhere.
- **All four norm axioms come from `Base/CoordSobolev/Linearity.lean`**
  (`phaseSupSobolevNorm_zero`, `_add_le`, `_neg`, `_complex_smul`, `_eq_zero_iff`); nothing about
  the norm is proved here, only descended from `ENNReal` to `R` under the `finite` field.
- **`smooth` is stated in the `fun p => toFun p.1 p.2` spelling** that the blueprint fixes, and
  `contDiff_uncurry` is the same term in `Function.uncurry` form (`Function.uncurry f` unfolds to
  `fun p => f p.1 p.2`), so no transport is ever needed. The regularity index is written
  `(top : ENat)`, which is Mathlib's `C^inf` and **not** the analytic order `omega`.
- **`AddCommGroup` is given explicit `nsmul`/`zsmul`/`sub` fields** (`nsmulRec`, `zsmulRec`,
  `fun a b => a + -b`). The structure-instance defaults do not synthesize here because the parent
  `Sub`/`SMul` instances are not declared separately.
- **The norm is built through `AddGroupNorm.toNormedAddCommGroup`**, so `norm_def` is `rfl` and the
  metric is the one induced by the norm. Mathlib warns that this route "creates bad definitional
  equalities" against a pre-existing `UniformSpace`; there is none on `PhaseSupW`, so the warning
  does not bite.
- **`instSMul` is declared before `instModule`**, so there are two definitionally equal paths to
  `SMul C (PhaseSupW d N)` (the standalone instance and `Module.toSMul`). This is the standard
  Mathlib shape for a hand-rolled module and the two agree by construction.

## Deferred tasks

- **Completeness is not proved and is not claimed.** `ImportedRegularizedEstimates` asks only for
  `NormedAddCommGroup` and `NormedSpace C` on `W`, so no `CompleteSpace` instance is needed by any
  consumer in the P16 plan. Whether `PhaseSupW d N` is complete is open here.
- **`N` bounded derivatives versus `C^inf`.** The divergence recorded above is the honest statement
  of what was proved. Narrowing the carrier's regularity requirement to `C^{N+1}` would need the
  whole `Base/CoordSobolev` Clairaut layer restated at finite order, which is the same obstruction
  register entry `MATH-P07-normseam` already carries for `eq:P07-leibniz`.
