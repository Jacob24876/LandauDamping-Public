---
module_path: LandauDamping/Base/CoordSobolev/Linearity.lean
import_path: LandauDamping.Base.CoordSobolev.Linearity
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
tags:
  - coordinate-derivative
  - directional-derivative
  - multi-index
  - sup-norm
  - phase-space
  - norm-axioms
  - d1-promotion-candidate
---

# Linearity of the coordinate and phase-space derivatives, and the `W^{N,inf}_{z,v}` norm axioms

`CoordSobolev.phaseSupSobolevNorm` is an `ENNReal`-valued functional on the **raw** type
`X d -> X d -> F`. This module supplies the four facts that make it a *norm* on the subtype of
jointly smooth fields -- subadditivity, `C`-homogeneity, negation invariance and positive
definiteness -- together with the derivative-level linearity they are read off from.
`LandauDamping/RegularizedVP/Concrete/FieldSpace.lean` bundles the result as
`RegularizedVP.PhaseSupW`.

## Main definitions

- `dirDeriv` — the Frechet derivative along a **fixed** vector `u` of an arbitrary real normed
  space, `(d_u g)(p) = Dg(p).u`. Total (junk `0` off the differentiable set), exactly like
  `coordDerivX`, of which it is the ambient-space generalization.
- `iteratedDirDeriv` — the multi-index iterate of `dirDeriv` along a family `e : Fin d -> E`,
  folded over `List.finRange d` in the same order `iteratedCoordDerivX` uses.
- `phasePosDir`, `phaseVelDir` — the position and velocity direction families
  `(e_j, 0)` and `(0, e_j)` read in the phase-space product `X d x X d`.
- `phaseDirDeriv` — `d_z^a d_v^b` acting on a function of `X d x X d`: the velocity fold first,
  then the position fold, matching `iteratedPhaseDeriv`'s order.

## Main theorems

- `dirDeriv_def`, `coordDerivX_eq_dirDeriv` — the unfolding lemma, and the `rfl` identity
  `coordDerivX j = dirDeriv (coordinateDirection j)` that lets the phase-space theory be read off
  the one-variable theory.
- `contDiff_dirDeriv`, `dirDeriv_clm` — `C^inf` preservation, and the commutation of a continuous
  linear map with one directional derivative.
- `iteratedDirDeriv_def`, `iteratedCoordDerivX_eq_iteratedDirDeriv` — the unfolding lemma, and the
  `rfl` identity between the coordinate and the directional multi-index derivative.
- `contDiff_iteratedDirDeriv` — `d_e^a` preserves `C^inf`; the `X d` case is the landed
  `FieldTrace.contDiff_iteratedCoordDerivX`.
- `iteratedDirDeriv_clm` — **the engine of every linearity statement in this file**: a continuous
  linear map commutes with `d_e^a` on a `C^inf` argument.
- `iteratedDirDeriv_add`, `iteratedDirDeriv_neg`, `iteratedDirDeriv_zero` — additivity (via
  `fst + snd` on the paired function), negation and the zero function.
- `iteratedDirDeriv_complex_smul` — a **complex** scalar passes through `d_e^a`, over any target
  that is a `C`-normed space with `SMulCommClass R C F`.
- `dirDeriv_snd_slice`, `dirDeriv_fst_slice` — freezing one slot of a product: differentiating the
  slice `y |-> G(z,y)` along `u` is differentiating `G` along `(0,u)`, and its mirror.
- `iteratedDirDeriv_snd_slice`, `iteratedDirDeriv_fst_slice` — the multi-index slice identities.
- `phaseDirDeriv_def`, `contDiff_phaseDirDeriv`, `phaseDirDeriv_clm` — the two-fold operator's
  unfolding, `C^inf` preservation and continuous-linear-map commutation.
- `iteratedPhaseDeriv_eq_phaseDirDeriv` — **the identity this module is organized around**: on a
  jointly `C^inf` field the nested one-variable folds with the other slot frozen coincide with the
  two-fold directional derivative of `Function.uncurry g` on `X d x X d`.
- `phaseDirDeriv_add`, `phaseDirDeriv_neg`, `phaseDirDeriv_zero`, `phaseDirDeriv_complex_smul` —
  linearity of the two-fold operator on jointly smooth arguments.
- `iteratedPhaseDeriv_zero_zero` — `d_z^0 d_v^0 g = g`, unconditional (no derivative is taken).
- `iteratedPhaseDeriv_add`, `iteratedPhaseDeriv_neg`, `iteratedPhaseDeriv_zero_fun`, `iteratedPhaseDeriv_complex_smul` — the same linearity in the `iteratedPhaseDeriv` spelling.
- `apply_le_phaseSupSobolevNorm` — the field's own value is bounded by its `W^{N,inf}_{z,v}` norm.
  This is `le_phaseSupSobolevNorm` at `a = b = 0` and needs **no** smoothness.
- `phaseSupSobolevNorm_zero`, `phaseSupSobolevNorm_eq_zero_iff` — the norm of the zero field, and
  positive definiteness. Both unconditional.
- `phaseSupSobolevNorm_add_le`, `phaseSupSobolevNorm_neg` — the triangle inequality and negation
  invariance, on jointly smooth fields.
- `phaseSupSobolevNorm_complex_smul` — absolute homogeneity over `C`, as an **equality**, which is
  what the `NormedSpace C` instance downstream needs. The `ENNReal` bookkeeping is
  `ENNReal.mul_iSup`, which carries no side condition.
- `iterate_dirDeriv_contDiff`, `foldr_dirDeriv_contDiff`, `iterate_dirDeriv_clm`, `foldr_dirDeriv_clm` — `private` iterate/fold scaffolding for the two `iteratedDirDeriv` interface lemmas.
- `iterate_dirDeriv_snd_slice`, `iterate_dirDeriv_fst_slice`, `foldr_dirDeriv_snd_slice`, `foldr_dirDeriv_fst_slice` — `private` iterate/fold scaffolding for the two slice identities.

## Mathematical role

Every linearity statement here carries a smoothness hypothesis, and that is forced rather than
convenient. `coordDerivX j f = fun x => fderiv R f x (coordinateDirection j)` is **total**:
`fderiv` returns the junk value `0` wherever `f` is not differentiable. Take `f` non-differentiable
at `x` and `g` smooth with `d_j g x != 0`; then `coordDerivX j (f + g) x = 0` while
`coordDerivX j f x + coordDerivX j g x = d_j g x != 0`. So `iteratedPhaseDeriv` is not additive in
general, and the triangle inequality of `phaseSupSobolevNorm` **fails on non-differentiable
elements**. The carrier of any normed space built from this functional must therefore require
smoothness, which is `RegularizedVP.PhaseSupW`'s recorded divergence from the source.

The organizing device is `dirDeriv`. Every derivative in `Base/CoordSobolev.lean` is a directional
Frechet derivative along a fixed vector, and `coordDerivX j = dirDeriv (coordinateDirection j)` by
`rfl`. The gain is that the *same* operator acts on the phase-space product `X d x X d` along the
two families `phasePosDir` and `phaseVelDir`, so `iteratedPhaseDeriv a b g` -- defined by nested
one-variable folds with the other variable frozen -- *equals* a two-fold `iteratedDirDeriv` applied
to `Function.uncurry g`. After that single identity every `add`/`smul`/`neg` statement is one
application of "a continuous linear map commutes with `iteratedDirDeriv`", and no second
development of phase-space calculus is needed.

## Downstream users

- `LandauDamping/RegularizedVP/Concrete/FieldSpace.lean` — the only consumer today. It uses
  `phaseSupSobolevNorm_zero`, `_add_le`, `_neg`, `_complex_smul`, `_eq_zero_iff` as the norm axioms
  of `RegularizedVP.PhaseSupW`, and `apply_le_phaseSupSobolevNorm` for `PhaseSupW.norm_apply_le`
  (the only property of the field space that assumption `A4` of
  `ass:P00B-imported-estimates` consumes).

## Compatibility notes

- **`C^inf` preservation and continuous-linear-map commutation for the *coordinate* derivative are
  reused, not re-proved.** `FieldTrace.coordDerivX_contDiffInf`,
  `coordDerivX_iterate_contDiffInf`, `foldr_coordDerivX_contDiffInf`
  (`Base/FieldTrace/FieldBound/Assembly.lean`), `FieldTrace.contDiff_iteratedCoordDerivX`
  (`Base/FieldTrace/PullbackField/ChainRule.lean`) and `FieldTrace.iteratedCoordDerivX_clm`
  (`Base/FieldTrace/FieldBound/Assembly.lean`) are all landed. The `dirDeriv`-level versions here
  are their *generalizations* to an arbitrary ambient normed space; they are stated fresh only
  because the landed ones are hard-wired to `X d` and the phase-space application needs
  `X d x X d`. Where a landed lemma applies verbatim it is used
  (`iteratedCoordDerivX_zero` inside `iteratedPhaseDeriv_zero_zero`).
- **The import of `Base/FieldTrace/PullbackField/ChainRule.lean` follows the sibling precedent.**
  `Base/CoordSobolev/{Leibniz,Separable,WordDeriv}.lean` all import it for the same reason.
- **One deliberate near-duplicate, and it is not a third copy.**
  `LandauDamping.Limit.iteratedCoordDerivX_add_fun` (`Limit/Profile/Defs.lean`) is
  `iteratedDirDeriv_add` at `e := coordinateDirection`, proved by the same `fst + snd` route. It
  cannot be imported here (`Base/` may not depend on `Limit/`), and this file deliberately does
  **not** restate it in the `coordDerivX` spelling, so no third copy exists. Register entry
  `PROM-P10-coordderiv-linear` records that the P10-layer copies collapse onto
  `iteratedDirDeriv_add` when that promotion is taken.
- **`inf` is `((top : ENat) : WithTop ENat)`**, Mathlib's `C^inf`, and **not** the analytic order
  `omega = (top : WithTop ENat)`. The source writes it `(top : ENat)`; the same term.
- The `SMulCommClass R C F` hypothesis on the two complex-scalar lemmas is what lets a complex
  scalar be read as an `R`-continuous-linear map. It holds for the concrete target `Fin d -> C`.

## Deferred tasks

- **Promotion.** Domain-agnostic throughout: no `LDParameters`, no field, no lattice, no `eps`,
  nothing Landau-damping-specific. It travels with `Base/CoordSobolev.lean` under register entries
  `M-batch` and `M-4-pile`, both restated in the landing commit to name this module.
- **No `iteratedCoordDerivX`-spelled linearity corollaries are stated here**, by choice: they would
  duplicate `Limit.iteratedCoordDerivX_add_fun` and
  `Limit.iteratedCoordDerivX_complex_const_mul`. Any future consumer that wants them should take
  the `PROM-P10-coordderiv-linear` promotion (move those two here) rather than add a third copy.
