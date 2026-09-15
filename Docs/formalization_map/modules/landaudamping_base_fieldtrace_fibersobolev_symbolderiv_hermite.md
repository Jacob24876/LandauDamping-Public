---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/SymbolDeriv/Hermite.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.Hermite
namespace: Hermite
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-hermite
    declaration: hermitePoly
    status: proved
    divergence: the Hermite polynomial is defined by the closed product form
      `H_beta(y) = prod_j h_{beta_j}(y_j)` rather than by the source's relation
      `H_beta = (-1)^{|beta|} e^{|y|^2} d^beta e^{-|y|^2}`. The two agree: the identification is
      `euclidCoordDerivFamily_gaussian` and the general-multi-index recursion is `hermitePoly_succ`,
      both on `landaudamping_base_fieldtrace_fibersobolev_symbolderiv_gaussianderiv.md`. Only
      `H_0 = 1` is proved in this module.
  - label: eq:P08-hermite
    declaration: hermiteP
    status: proved
    divergence: the source's recursion in one variable, carried as a `Polynomial R` so that the
      derivative in the recursion is algebraic and needs no differentiability side condition.
  - label: eq:P08-Sigma
    declaration: exists_hermiteSup
    status: proved
    divergence: the `kappa_beta < infinity` clause of `eq:P08-Sigma` only, with the constant bound
      outside the quantifier over `y` per the uniform-by-type rule. The finiteness is proved of
      `hermitePoly`, the closed product form; that form **is** the source's `H_beta`, by
      `euclidCoordDerivFamily_gaussian` on
      `landaudamping_base_fieldtrace_fibersobolev_symbolderiv_gaussianderiv.md`. That identification
      is what promoted this row from `partial`, and it is why the row now carries no narrowing
      beyond naming one clause of a three-clause display.
  - label: eq:P08-Sigma
    declaration: hermiteSupConst
    status: proved
    divergence: the constant `kappa_beta` of `eq:P08-Sigma`; the companion constants `mu_n` and
      `Sigma^{(n)}` of the same display are on
      `landaudamping_base_fieldtrace_fibersobolev_symbolderiv_symbolconstants.md`. It is the
      supremum of the closed product form, which is the source's `H_beta` by
      `euclidCoordDerivFamily_gaussian`.
tags:
  - field-trace
  - hermite-polynomials
  - gaussian-regularizer
  - epsilon-uniform
  - harmonic-analysis
  - landau-damping
---

# The Hermite polynomials of `exp(-|y|^2)` and the constants `kappa_beta` of `eq:P08-Sigma`

The polynomial layer under `lem:P08-sigma-deriv`, which bounds every `eta`-derivative of the
Gaussian regularizer symbol `sigma_eps(k,eta) = exp(-eps^2 <k,eta>^2)` by
`Sigma^{(|beta|)} <k,eta>^{-|beta|}` with a constant that does **not** depend on `eps`. This module
builds the Hermite polynomials of `exp(-|y|^2)` and the finite constants
`kappa_beta = sup_y |H_beta(y)| exp(-|y|^2/2)` that make that uniformity possible.

## Main definitions

- `hermiteP` -- the one-dimensional physicists' Hermite polynomials by the source's recursion `h_0 = 1`, `h_{n+1} = 2X h_n - h_n'`, as a `Polynomial R`.
- `hermitePoly` -- the multi-index Hermite polynomial on the `l^2`-structured frequency space, as the product `prod_j h_{beta_j}(y_j)`.
- `hermiteSupConst` -- **`kappa_beta`**, the supremum of `|H_beta(y)| exp(-|y|^2/2)`.

## Main theorems

- `hermiteP_zero`, `hermiteP_succ` -- the recursion, as unfolding lemmas.
- `hermitePoly_zero` -- `H_0 = 1`.
- `exists_sup_abs_polyEval_mul_gaussian` -- for any polynomial `p`, `|p(u)| exp(-u^2/2)` is bounded, with the constant `sum_i |p_i| M_i` bound before `u`.
- `exists_hermiteSup` -- **`kappa_beta < infinity`**, the `eq:P08-Sigma` clause.
- `abs_hermitePoly_mul_gaussian_le` -- `kappa_beta` dominates pointwise, with the `BddAbove` side condition of the supremum discharged *inside* the lemma.
- `hermiteSupConst_nonneg` -- nonnegativity.
- `hermiteSupConst_zero` -- `kappa_0 = 1`; the sup of `exp(-|y|^2/2)` is attained at the origin.

## Mathematical role

The product definition is what makes `kappa_beta < infinity` a one-line factorization rather than
an induction: on the `l^2`-structured space `|y|^2 = sum_j y_j^2`, so both `|H_beta(y)|` and
`exp(-|y|^2/2)` factor over coordinates and the sup factors with them. `kappa_beta` depends on
`beta` alone -- never on `eps` -- and that is the entire content of `rem:P08-P04-gap`: the `O(eps)`
bound on `[v_j, S_eps]` available from P04 is worthless downstream, because the commutator is always
composed with `D_t S_eps`, whose norm is `O(eps^{-1})`.

`abs_hermitePoly_mul_gaussian_le` states the boundedness *inside* the conclusion rather than
assuming it. A supremum over `R` of an unbounded family is junk (`0`), so a version that took
`BddAbove` as a hypothesis would be vacuous exactly where it is needed -- the same failure mode as
the repo's four-times-measured `toReal top = 0` trap.

## Downstream users

`SymbolDeriv/GaussianDeriv.lean` (the Hermite identification and the multi-index recursion),
`SymbolDeriv/SymbolConstants.lean` (`SigmaConst`, `SigmaConst_zero`), `SymbolDeriv/SigmaDeriv.lean`
(`lem:P08-sigma-deriv`, which consumes `abs_hermitePoly_mul_gaussian_le`), and
`Gevrey/Nonlinear/Witness/HermiteNonvanishing.lean`, which needs the one fact about `hermiteP` this
module never states -- that it is a **nonzero** polynomial. `natDegree_hermiteP_le`,
`coeff_hermiteP_self` and `hermiteP_ne_zero` are stated in `LandauDamping.Nonlinear` and live in
that file, because the degree of `h_n` is used by nothing but the `S^in` nondegeneracy while this
module sits at the root of the chain.

## Compatibility notes

**Relocated from `LandauDamping/Gevrey/Nonlinear/Hermite.lean` on 2026-08-10, namespace
`LandauDamping.Nonlinear` -> `Hermite`** (`PROM-P08-sigmaderiv`, and the P08 source's own flag F4).
No statement and no proof changed; `hermiteSupConst_zero` arrived in the same move from
`Gevrey/Nonlinear/Constants.lean`, where it had been stated only because `SigmaConst_zero` used it.
The namespace is deliberately **not** `FieldTrace`: `hermiteP`, `hermitePoly` and `kappa_beta` are
not field-trace objects, and the P04 layer is only where they belong by *dependency*, not by
subject.

The P08 blueprint defines `hermitePoly` *by* the multi-index recursion and derives the closed form.
This module inverts that: the product is the definition and the one-dimensional recursion is
`hermiteP` itself. The reason is that the multi-index recursion's right-hand side contains a
coordinate derivative of a function on `EuclideanSpace`, while the repo's `coordDerivX` lives on the
sup-normed `X d`, so the blueprint's item 22 as literally written does not typecheck; going through
the product avoids the norm seam entirely for everything this module proves. The recursion and the
Gaussian identification are proved in `SymbolDeriv/GaussianDeriv.lean` over the real-valued twin
`CoordSobolev.euclidCoordDerivFamily`, so the inversion costs nothing in the end.

`FieldTrace.exists_sup_abs_pow_mul_gaussian` was `private` until this layer was written; the
`private` was removed (no statement change) rather than the lemma duplicated.

## Deferred tasks

Promotion: `exists_sup_abs_polyEval_mul_gaussian` carries no Landau-damping content and remains an
`AnalysisBase` candidate beside `Base/FieldTrace/FiberSobolev/KernelBounds.lean`'s Gaussian bounds;
it is not currently owed to any open batch, since `PROM-P08-base` was narrowed on 2026-08-10 to
drop the Hermite layer entirely.

Previously open on this module's predecessor page and named in the register as
`MATH-P08-sigmaderiv-open`: the general-multi-index recursion of `eq:P08-hermite` (blueprint item
23) and items 26-31. **All landed on 2026-08-05** in what are now `SymbolDeriv/GaussianDeriv.lean`,
`SymbolDeriv/SymbolConstants.lean` and `SymbolDeriv/SigmaDeriv.lean`, and that entry is
`status: closed` in the register; its channel points here because this is where the `hermiteP` /
`hermitePoly` layer it waited on now lives. Slice 4 has since landed too
(`Gevrey/Nonlinear/VelocityExpansion.lean`, `Gevrey/Nonlinear/VelocityNorm.lean`), so nothing of
slice 3b or slice 4 remains that could reopen it.

No `sorry`/`admit`/`axiom`.
