---
module_path: LandauDamping/Base/CoordSobolev/Separable.lean
import_path: LandauDamping.Base.CoordSobolev.Separable
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
tags:
  - coordinate-derivative
  - multi-index
  - separable-product
  - sup-norm
  - l2-carrier
  - norm-seam
  - d1-promotion-candidate
---

# Coordinate derivatives on the `l^2` carrier, and the multi-index derivative of a separable product

Two pieces of coordinate calculus, both domain-agnostic, both forced by the same seam: the
repository's `coordDerivX`/`iteratedCoordDerivX` act on `Geometry.X d = Fin d -> R` with Mathlib's
**sup** (Pi) norm, while every frequency variable in the cylinder layer lives on
`EuclideanSpace R (Fin d)` with the **l^2** norm.

## Main definitions

- `euclidCoordDerivX` -- one coordinate derivative `d_{xi_j} F` of a function on the `l^2` frequency space, read through the change of norm `toEuclid`.
- `euclidCoordDerivFamily` -- the multi-index derivative family `beta |-> d^beta_xi F` on the `l^2` frequency space, for an arbitrary real normed codomain.
- `sepProd` -- a coordinate-separable product `x |-> prod_j phi_j(x_j)` on the sup-normed carrier.

## Main theorems

- `euclidCoordDerivX_apply`, `euclidCoordDerivFamily_apply` -- unfolding lemmas.
- `euclidCoordDerivFamily_zero` -- `d^0 F = F`, unconditionally.
- `euclidCoordDerivFamily_const_smul` -- a scalar constant passes through `d^beta_xi`.
- `euclidCoordDerivFamily_comp_smul` -- **the dilation chain rule** `d^beta_xi [F(c.)] = c^{|beta|} (d^beta F)(c.)`, one factor of `c` per derivative.
- `contDiff_euclidCoordDerivFamily` -- `d^beta_xi` preserves `C^inf` on the `l^2` carrier.
- `euclidCoordDerivFamily_add_single` -- **peeling one derivative**, `d^{beta+e_i}_xi F = d_{xi_i}(d^beta_xi F)`; this is where Clairaut is spent, hence the `ContDiff R inf` hypothesis.
- `euclidCoordDerivX_eq_fderiv` -- `d_{xi_j} F (xi) = DF(xi)[e_j]`, at `DifferentiableAt` and **not** `ContDiff R inf`.
- `euclidCoordDerivX_mul` -- the product rule on the `l^2` carrier, also at `DifferentiableAt`.
- `euclidCoordDerivX_const_mul` -- a complex constant passes through `d_{xi_i}`, at `DifferentiableAt`.
- `euclidCoordDerivX_ofReal` -- **`d_{xi_i}` commutes with the inclusion `R -> C`**, at `DifferentiableAt`; the one seam between a real symbol's derivative bounds and a complex-valued expansion.
- `euclidCoordDerivX_add`, `euclidCoordDerivX_sum` -- additivity in two summands and over a `Finset`, at `DifferentiableAt`.
- `coordDerivX_eq_deriv_update` -- **the load-bearing reduction**: one coordinate derivative is the one-variable derivative along the corresponding coordinate line.
- `sepProd_apply`, `sepProd_eq_mul_erase` -- unfolding, and splitting off one factor.
- `contDiff_sepProd` -- a separable product of `C^inf` factors is `C^inf`.
- `coordDerivX_sepProd` -- one coordinate derivative differentiates exactly one factor.
- `contDiff_iterate_deriv` -- `deriv^[n]` preserves `C^inf` in one variable.
- `iterate_coordDerivX_sepProd` -- repeated differentiation along one axis.
- `foldr_sepProd` -- `private`; the separable product through the `foldr` over a duplicate-free list of axes.
- `iteratedCoordDerivX_sepProd` -- **`d_x^beta prod_j phi_j(x_j) = prod_j phi_j^{(beta_j)}(x_j)`**.
- `euclidCoordDerivFamily_of_sepProd`, `euclidCoordDerivX_of_sepProd` -- the consumer forms on the `l^2` carrier.

## Mathematical role

`euclidCoordDerivFamily` is the **real-valued twin of `Background.coordDerivFamily`**. That
declaration (`Gevrey/Background/Identity/Leibniz.lean`) packages exactly this composition, but with
the codomain fixed to `C` for no reason its proof needs, so a real-valued symbol -- the Gaussian
regularizer symbol `sigma_eps` of P08, for one -- cannot use it. The bodies of the two definitions
agree syntactically at `G = C`.

A measured correction to the diagnosis in register entry `MATH-P08-sigmaderiv-open`, which reads
"the repo's bridge ... is complex-valued and would need a real-valued twin": that is true of
`Background.coordDerivFamily`, but **`coordDerivX` and `iteratedCoordDerivX` were already generic in
the codomain** (`Base/CoordSobolev.lean`, `{F} [NormedAddCommGroup F] [NormedSpace R F]`). So there
was never a `C`-versus-`R` obstruction in the derivative itself, and the twin is a four-line copy.
What the seam actually cost is the second half of this module.

`iteratedCoordDerivX_sepProd` is that second half, and it is the reusable content. A Gaussian on the
`l^2` carrier factorizes over coordinates, `exp(-|y|^2) = prod_j exp(-y_j^2)`, and so does every
multi-index derivative of it; the lemma turns a `d`-dimensional multi-index derivative into `d`
one-variable derivatives with no cross terms. The mechanism is `coordDerivX_eq_deriv_update`:
restricted to the `i`-th coordinate line, the product over `j != i` is a literal constant, so the
whole product rule collapses to `deriv_const_mul`. The route that does *not* work is trying to
differentiate a `Finset.prod` directly -- there is no clean Mathlib `HasFDerivAt.finset_prod` to
lean on, and hand-rolling the continuous-linear-map-valued product rule over a `Finset` is both
verbose and unnecessary.

`euclidCoordDerivFamily_comp_smul` is the `l^2` reading of the repo's existing
`FieldTrace.iteratedCoordDerivX_scaling`. It is what a substitution `y = eps*eta` costs: exactly
`eps^{|beta|}`, with no error term.

`euclidCoordDerivX_eq_fderiv`, `euclidCoordDerivX_mul`, `euclidCoordDerivX_const_mul`,
`euclidCoordDerivX_ofReal`, `euclidCoordDerivX_add` and `euclidCoordDerivX_sum` are all stated at
`DifferentiableAt`, not at `ContDiff R inf`, and that is the point of them: a **first-order**
statement on the `l^2` carrier should not have to pay for the Clairaut machinery, which is stated at
`inf` throughout and is the residue `MATH-P07-normseam` records. This is what lets P08's gate G4-A
route (`eq:P08-calculus` at `N = 1` with the free word `fun _ => j`) run without a smoothness
hypothesis on the profile anywhere.

`euclidCoordDerivFamily_add_single` is the one exception, and the exception is informative. Peeling
`d^{beta+e_i} = d_{xi_i} d^beta` **is** Clairaut -- the two sides interleave the axes differently,
and only the commutation of coordinate derivatives identifies them -- so it carries
`ContDiff R inf`. P08's expansion of `eq:P08-vSeps` applies it to the **regularizer symbol only**,
which is a Gaussian and therefore smooth for free; the profile side of the same induction is peeled
on the *Fourier* side instead (`i d_{eta_i} widehat{v^delta h} = widehat{v^{delta+e_i} h}`, which is
`eq:P08-calculus` at order one). That asymmetry is exactly what gate G4-A buys, and it is why
nothing here has to strengthen a profile hypothesis to `ContDiff R inf`.

`euclidCoordDerivX_ofReal` exists because `eq:P08-sigma-deriv` bounds the **real** symbol's
derivatives while the expansion it feeds lives in `C`. Reading a real derivative through the
inclusion is first-order and so free; without the lemma the whole symbol side would have to be
re-derived complex-valued, and the existing bounds would not apply.

## Regularity is a hypothesis, not a weakening

`coordDerivX` is total and junk-tolerant -- `fderiv` is `0` off the differentiability set -- so every
identity here carries a smoothness hypothesis on the one-variable factors, and the identities are
simply false without one. `ContDiff R inf` rather than a finite order only because the ambient
iterate/`foldr` machinery (`FieldTrace.coordDerivX_iterate_contDiffInf`,
`foldr_coordDerivX_contDiffInf`) is stated at `inf`; nothing in these arguments needs more than
`|beta| + 1` derivatives. This is the same residue that `MATH-P07-normseam` records for
`Base/CoordSobolev/Leibniz.lean`, in a new place, and it is **not** load-bearing for any headline
statement downstream of this module: P08's consumer is the Gaussian, which is entire.

## Downstream users

`Base/FieldTrace/FiberSobolev/SymbolDeriv/GaussianDeriv.lean` (`eq:P08-hermite` at a multi-index)
and `.../SymbolDeriv/SigmaDeriv.lean` (`lem:P08-sigma-deriv`). Both state their derivatives as
`euclidCoordDerivFamily`, i.e. on the carrier `FieldTrace.sepsSymbol`'s velocity-frequency slot
actually lives on.

`Gevrey/Nonlinear/VelocityWeight.lean` (`eq:P08-calculus` at `|delta| = 1`, the `|gamma| = 1` product
rule) and `Gevrey/Nonlinear/VelocityExpansion.lean` (`eq:P08-vSeps` at a general multi-index), which
consume the peel, the `R -> C` seam, and the two additivity lemmas.

## Compatibility notes

**This module contains no Leibniz rule and must not grow one.** A multi-index Leibniz rule
`leibniz_iteratedCoordDerivX_mul` is the expensive half of gate G4-B of the P08 blueprint, which is
resolved as **G4-A**; adding it here would fire register entry `MATH-P07-wordindex` and require
`MATH-P07-normseam` to be amended, and that is a human decision rather than a mid-run one.
Re-measured when `eq:P08-vSeps` was proved: `loogle` for `iteratedFDeriv _ _ (fun x => _ * _)`
returns **only** `norm_iteratedFDeriv_mul_le`, a norm bound, so there is no multivariate Leibniz
*identity* in Mathlib to reuse and one would have to be built from scratch.

`euclidCoordDerivFamily_add_single` is **not** that rule and does not open the door to it. It peels a
single derivative off `d^beta` of *one* function; a Leibniz rule expands `d^gamma` of a *product* into
`2^{...}`-many terms and is what needs the finite-order Clairaut this repository lacks. The peel is
`FieldTrace.iteratedCoordDerivX_add_single` transported through the change of norm, and that lemma
already existed.

## Deferred tasks

Promotion (`M-batch`): this module carries no lattice, mode, Fourier, regularizer or
Landau-damping content -- it is coordinate calculus on `Fin d -> R` plus a product formula -- and
travels to `AnalysisBase` with `Base/CoordSobolev.lean`. It wants adding to that register entry's
inventory.

Owed elsewhere, and **not** done in this slice because the file is outside its ownership:
`Background.coordDerivFamily` should be re-pointed at `euclidCoordDerivFamily` so the repository
keeps one notion instead of two. The bodies agree syntactically at `G = C`, so this is a
`def ... := euclidCoordDerivFamily` plus an `rfl` lemma; the `rfl` has not been elaborated and
should be checked before landing.

No `sorry`/`admit`/`axiom`.
