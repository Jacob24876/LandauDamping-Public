---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/SymbolDeriv/GaussianDeriv.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.GaussianDeriv
namespace: Hermite
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-hermite
    declaration: euclidCoordDerivFamily_gaussian
    status: proved
    divergence: the source's defining relation `d^beta e^{-|y|^2} = (-1)^{|beta|} H_beta e^{-|y|^2}`,
      with `H_beta` the closed product form `Hermite.hermitePoly` that the companion module took as
      the definition -- so this row is what identifies that form with the source's `H_beta`.
      `d^beta` is said as `CoordSobolev.euclidCoordDerivFamily`, the multi-index coordinate
      derivative read on `EuclideanSpace R (Fin d)`, which is the space the source's `y` and
      `sepsSymbol`'s velocity-frequency slot both live on; that is a choice of carrier, not a
      narrowing of the statement.
  - label: eq:P08-hermite
    declaration: hermitePoly_succ
    status: proved
    divergence: the source's recursion `H_{beta+e_j}(y) = 2 y_j H_beta(y) - d_{y_j} H_beta(y)` at a
      general multi-index (Step 1 of the proof of `lem:P08-sigma-deriv`), recovered from the closed
      product form rather than taken as the definition. The derivative is
      `CoordSobolev.euclidCoordDerivX`, the same carrier choice as above.
tags:
  - field-trace
  - hermite-polynomials
  - gaussian-regularizer
  - multi-index
  - harmonic-analysis
  - landau-damping
---

# `eq:P08-hermite`: the multi-index derivative of `exp(-|y|^2)` is `H_beta` times the Gaussian

Step 1 of the source's proof of `lem:P08-sigma-deriv`: the identification the source *defines*
`H_beta` by, together with its own recursion. The companion module `SymbolDeriv/Hermite.lean` takes
the closed product form as the definition of `H_beta`; this module is what ties that form to the
source's. Nothing here mentions the regularizer symbol -- it is the bare Gaussian on the `l^2`
frequency space.

## Main theorems

- `contDiff_hermiteP_eval` -- polynomial evaluation is `C^inf`.
- `deriv_hermiteP_eval` -- the analytic derivative of `u |-> h_n(u)` is the evaluation of the algebraic one.
- `iterate_deriv_gaussian` -- **`eq:P08-hermite` in one variable**: `(d/du)^n e^{-u^2} = (-1)^n h_n(u) e^{-u^2}`.
- `hermitePoly_eq_mul_erase` -- splitting one factor off the product form of `H_beta`.
- `hermitePoly_succ` -- **`eq:P08-hermite`, the recursion** `H_{beta+e_j} = 2 y_j H_beta - d_{y_j} H_beta`.
- `euclidCoordDerivFamily_gaussian` -- **`eq:P08-hermite`**: `d^beta_y e^{-|y|^2} = (-1)^{|beta|} H_beta(y) e^{-|y|^2}`.

## Mathematical role

`SymbolDeriv/Hermite.lean` defines `hermitePoly` by the closed product form
`H_beta(y) = prod_j h_{beta_j}(y_j)`, because that makes `kappa_beta < infinity` a one-line
factorization. What it does not do is connect that form to the object the source *defines*, namely
`H_beta := (-1)^{|beta|} e^{|y|^2} d^beta_y e^{-|y|^2}`. `euclidCoordDerivFamily_gaussian` is that
connection.

The route is cheap because both sides factorize. On the `l^2`-structured space
`exp(-|y|^2) = prod_j exp(-y_j^2)`, and `CoordSobolev.iteratedCoordDerivX_sepProd` says the
multi-index derivative of a coordinate-separable product is the product of one-variable derivatives.
So the `d`-dimensional statement reduces to `iterate_deriv_gaussian`, a four-line induction on the
`hermiteP` recursion, with `(-1)^{sum_j beta_j} = prod_j (-1)^{beta_j}` doing the sign bookkeeping.

## Downstream users

`SymbolDeriv/SigmaDeriv.lean`: `euclidCoordDerivFamily_gaussian` supplies `eq:P08-sigma-chain`, the
exact closed form of `d^beta_eta sigma_eps`. Through it,
`Gevrey/Nonlinear/Witness/HermiteNonvanishing.lean` reads the same identity for **nonvanishing**
rather than for a bound.

## Compatibility notes

**Relocated from `LandauDamping/Gevrey/Nonlinear/Regularizer/Gaussian.lean` on 2026-08-10, namespace
`LandauDamping.Nonlinear` -> `Hermite`** (`PROM-P08-sigmaderiv`). No statement and no proof changed.
The `mu_n` half of that file went to `SymbolDeriv/SymbolConstants.lean` instead, because `mu_n` is a
Gaussian moment rather than a Hermite fact and travels with `Sigma^{(n)}`.

**The derivative is said on the `l^2` carrier.** The P08 blueprint writes items 22 and 23 with
`CoordSobolev.iteratedCoordDerivX`, which cannot typecheck: that operator acts on the sup-normed
`Geometry.X d` while the source's `y` and `sepsSymbol`'s velocity-frequency slot are
`EuclideanSpace R (Fin d)`. The fix is `CoordSobolev.euclidCoordDerivFamily`
(`Base/CoordSobolev/Separable.lean`), the real-valued twin of `Background.coordDerivFamily`. The two
carriers are the same set with equivalent norms, so this is a choice of *how to say* `d^beta`, not a
change of statement.

The blueprint's item 22 asks for `hermitePoly` defined *by* the multi-index recursion with the
closed form derived; the companion module inverted that, and this module closes the inversion by
proving the recursion (`hermitePoly_succ`) as a theorem.

## Deferred tasks

None. No `sorry`/`admit`/`axiom`.
