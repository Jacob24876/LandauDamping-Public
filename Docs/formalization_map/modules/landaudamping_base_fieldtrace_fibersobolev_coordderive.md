---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/CoordDerivE.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.CoordDerivE
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - coordinate-derivative
  - clairaut
  - finite-order
  - d1-quarantine
  - landau-damping
---

# The coordinate-derivative calculus on `EuclideanSpace`

`coordDerivE`, its multi-index fold `iteratedCoordDerivE`, and the facts every consumer of the
`M007.b` Plancherel chain needs about them: smoothness preservation, Clairaut, commutation of one
derivative past a fold, and the **peel-one** identity `∂_i (∂^β f) = ∂^{β + e_i} f`.

Split out of `FiberSobolev/BracketWeight.lean` on 2026-09-05, when the finite-order half was
added: the two ideas (this calculus; the Japanese-bracket weight and Plancherel-for-derivatives)
are independent, and the combined file would have crossed the repository's size seam. The `C^∞`
half is the verbatim `M007.b` prelude that lived there before, moved unchanged, together with
`sum_update_succ`.

## Main definitions

- `coordDerivE` — the coordinate partial `∂_j f = fderiv f · e_j` on `EuclideanSpace ℝ (Fin d)`,
  with `e_j = EuclideanSpace.single j 1`.
- `iteratedCoordDerivE` — its multi-index fold, folded **exactly** like
  `CoordSobolev.iteratedCoordDerivX` (same `foldr` over `List.finRange d`), which is what makes
  the `X d ↔ E` bridge of `M007.g` three short inductions.

## Main theorems

Each appears twice, at `C^∞` and at a finite order.

- `contDiff_coordDerivE` / `contDiff_coordDerivE_of_le` — one derivative costs one order.
- `coordDerivE_comm` / `coordDerivE_comm_of_le` — Clairaut; the finite form is at `C^2`, which is
  sharp for two derivatives (`ContDiffAt.isSymmSndFDerivAt`).
- `contDiff_iterate_coordDerivE`, `contDiff_foldDeriv`, `contDiff_iteratedCoordDerivE` and their
  `_of_le` forms — a fold costs the total degree it carries.
- `coordDerivE_comm_iterate`, `coordDerivE_iterate_iterate_comm`, `foldDeriv_erase` and their
  `_of_le` forms — commuting a derivative to the front of a fold.
- `coordDerivE_iteratedCoordDerivE` / `coordDerivE_iteratedCoordDerivE_of_le` — the add-one
  (peel-one) identity. **This is what keeps the whole `M007.b` induction inside the
  coordinate-partial bundle**, so `S3RegE`'s hypotheses suffice throughout.

## Two orders, and what the finite budgets cost

The `C^∞` statements are what a mollified (`ε > 0`) profile satisfies and what the
Gevrey-existence workflow has always used. The finite ones were added for
`MATH-R9-limit-class-membership`: the `ε` limit of a truncated moment hierarchy is provably only
finitely differentiable, so `FieldTrace.S3RegE`/`S3RegX` cannot ask for `C^∞` and now do not.

**The finite budgets are Mathlib's Clairaut cost, not sharpness claims.** A swap performed at the
top of a fold of total degree `D` needs `C^{D+2}`, so the peel-one identity at degree `D` — whose
two sides carry `D + 1` derivatives — lands at `C^{D+3}` rather than at the mathematically
sufficient `C^{D+1}`. Closing that gap would need an `n`-fold symmetry of `iteratedFDeriv`, which
Mathlib does not have. The price is two velocity moments in the `ε`-limit budget, and it is
recorded on `MATH-R9-limit-class-membership`.

## Correspondence notes

- **No `alignment:` rows.** Nothing here carries a P00A label: the packet's labels in this region
  are `eq:P00A-fiber-Wq2` and `prop:P00A-field-WNinf-x`, and neither the coordinate-derivative
  calculus nor the peel-one identity has a label of its own. `M0NN.x` milestone tags are never
  `label:` values.
- The `C^∞` half is a verbatim move from `BracketWeight.lean` (itself a verbatim port of
  `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 208–689 at TestProject tag
  `phase4-reference`, `d806e17`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Promotion is open**, on the same terms as `BracketWeight.lean`'s: nothing in this module
  mentions a lattice, a mode, a field, a weight, `LDParameters`, `ε` or Landau damping, so it is a
  promotion candidate for `AnalysisBase` in the same way `Base/CoordSobolev.lean` is. Registered
  as `PROM-R9-finite-order-coord-calculus`.
