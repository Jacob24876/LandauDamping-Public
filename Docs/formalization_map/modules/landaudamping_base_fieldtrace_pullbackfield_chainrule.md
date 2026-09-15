---
module_path: LandauDamping/Base/FieldTrace/PullbackField/ChainRule.lean
import_path: LandauDamping.Base.FieldTrace.PullbackField.ChainRule
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - pullback-field
  - chain-rule
  - clairaut
  - multi-index
  - coordinate-derivative
  - free-transport
  - d1-quarantine
  - landau-damping
---

# The exact iterated affine-pullback chain rule

P00A's `M005` / `L6` / `S4`. Twenty-three declarations, arriving with Phase 4 Stage 5 slice 9.
**No `alignment:` rows** -- the packet's chain-rule lemma is *first-order only*, and its two
labels are cited in the `Bounds` module against the first-order corollaries; see "The labelled
lemma is first-order" below.

## Main theorems

- `contDiff_iteratedCoordDerivX` -- the multi-index coordinate derivative preserves `C^inf`.
- `coordDerivX_comm` -- **Clairaut**: coordinate derivatives of a `C^inf` function commute.
- `coordDerivX_comm_iteratedCoordDerivX` -- one derivative passes through a multi-index one.
- `iteratedCoordDerivX_add_single`, `iteratedCoordDerivX_add` -- **multi-index additivity**
  `d^{alpha+beta} = d^alpha d^beta`.
- `coordDerivX_const_smul`, `coordDerivX_translation`, `coordDerivX_scaling` -- the three
  single-step chain rules.
- `iteratedCoordDerivX_const_smul`, `iteratedCoordDerivX_translation`, `iteratedCoordDerivX_scaling`
  -- their multi-index forms.
- `pullback_iteratedPhaseDeriv` -- **`S4`/`L6`**, the deliverable:
  `d_z^alpha d_v^beta [Phi(z + t v)] = t^{|beta|} (d_x^{alpha+beta} Phi)(z + t v)`.

Eleven helpers are `private`. The source exports all of them; nothing outside this file uses any,
and the multi-index forms are the interface.

- `coordDerivX_comm_iterate` -- Clairaut past a single-axis iterate.
- `coordDerivX_comm_foldr` -- Clairaut past the fold.
- `foldr_iterate_congr` -- the fold depends only on the multi-index's values on the list.
- `foldr_add_single` -- the one-derivative peel, with the incremented index supplied abstractly.
- `iterate_coordDerivX_const_smul` -- a real scalar through a single-axis iterate.
- `iterate_coordDerivX_translation` -- translation through a single-axis iterate.
- `iterate_coordDerivX_scaling` -- scaling through a single-axis iterate, giving `t ^ m`.
- `foldr_const_smul` -- a real scalar through the fold.
- `foldr_translation` -- translation through the fold.
- `foldr_scaling` -- scaling through the fold, giving `t` to the list-map sum.
- `sum_map_finRange` -- that list-map sum equals the `Finset` sum, by `Nodup`.

## The identity is exact, and that is why slice 9 is cheap

There is no error term and no constant. Every phase-space derivative of the pullback is a single
`x`-derivative of `Phi` at the shifted point, times a power of `t`. So the `W^{N,inf}_{z,v}` bound
in `Bounds` costs nothing beyond the `W^{N,inf}_x` bound slice 8 already proved -- the whole of
`L7` is this identity plus `t^{|beta|} <= (max 1 T)^N`.

## Why the additivity is the delicate step

`d_x^{alpha+beta} = d_x^alpha d_x^beta` is **false definitionally**. Both sides are `foldr`s over
`List.finRange d`, and the fold interleaves the axes differently on the two sides; only Clairaut
identifies them. The induction peels one derivative off a specific axis and has to know the
remaining exponents are unchanged, which is `foldr_add_single`.

That lemma takes the incremented multi-index **abstractly**, as a `delta` with `delta i = gamma i
+ 1` and `delta = gamma` off `i`, rather than writing `(gamma + Pi.single i 1) j` inside the
`foldr` binder. With the literal spelling the induction hypothesis is about a different function
and the proof does not close. The source discovered this and the abstraction is ported verbatim.

## The labelled lemma is first-order

`lem:P00A-pullback-chain-rule` (P00A line 191) states, for `Phi in C^{m+1}`, only

    grad_v G = t (grad_x Phi)(z+tv),    grad_z G = (grad_x Phi)(z+tv)

(`eq:P00A-chain-rule`), and then `Dt G = 0` and `Dt . G = 0`. It says nothing about higher
derivatives. `pullback_iteratedPhaseDeriv` is therefore **stronger than anything the packet
states**: it is the unlabelled sublemma `S4` / milestone `M005`, needed because `W^{N,inf}` asks
for all orders up to `N` and the first-order identity does not iterate by itself (each iteration
needs Clairaut and the additivity above).

The blueprint's label table says only "the affine chain rule" for these two labels, without naming
a declaration. Resolving them against the packet puts them on `pullback_coordDerivX_v` and
`pullback_coordDerivX_z` in `Bounds`, under a **weaker** hypothesis than the packet's (`Differentiable`
rather than `C^{m+1}`). This module carries no rows.

## Migration notes

- **The three `C^inf`-preservation facts are imported, not re-proved.** The source states them
  here as `contDiff_coordDerivX_gen`, `contDiff_iterate_coordDerivX_gen` and
  `contDiff_foldr_iterate`. Slice 8 had already needed them for the vector-to-component reduction
  in `FieldBound/Assembly`, where they were `private`; slice 9 **drops the `private`** rather than
  duplicating three proofs. The import direction is the source's own (`PullbackField` imports
  `FieldBound`), so nothing is inverted. Only the multi-index form
  `contDiff_iteratedCoordDerivX` is new here.
- **`ContDiff R inf`, not `ContDiff R top`.** Mathlib's `inf` is `((top : ENat) : WithTop ENat)`,
  which is the source's `(top : ENat)` under the coercion -- the same term, and strictly below the
  analytic order `omega`. The one place this shows is Clairaut's side goal
  `minSmoothness R 2 <= inf`, discharged through `WithTop.coe_le_coe` exactly as the source does.
- **`coordDerivX_const_smul` is the real-scalar sibling** of
  `ModeDerivatives.coordDerivX_const_mul` (complex multiplication). Both are needed: the scaling
  chain rule produces a real `t ^ m`, the mode calculus a complex coefficient.
- **`coordinateDirection` vs `Pi.single`.** The repo's `coordDerivX` is defined through
  `Geometry.coordinateDirection j`, which *is* `Pi.single j 1`; the source's `show ... (Pi.single
  j 1) ...` steps go through by definitional unfolding, but `coordDerivX_scaling`'s closing `simp`
  needs `coordinateDirection` in its simp set to finish the last rewrite.
- **`change`, not `show`.** Five of the source's `show` steps change the goal definitionally,
  which `linter.style.show` (on under `lake build`, off under the bare `lean` that
  `check_scratch.py` runs -- a recorded `AGENTS.md` known issue) flags. They are `change`.

## Downstream users

`Bounds` entirely: `pullback_iteratedPhaseDeriv` is the whole content of `pullbackField_WNinf_bound`
(`L7`/`M011`), and `coordDerivX_scaling`/`coordDerivX_translation` are the two single-step rules
its `C^1` corollaries run on.

## Compatibility notes

- Imports `Mathlib` and `Base/FieldTrace/FieldBound/Assembly`.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/PullbackField.lean` lines 1-435 at
  TestProject tag `phase4-reference` (`d806e17`), less the three `C^inf`-preservation lemmas noted
  above, modulo the deviations listed.

## The same calculus at a finite order (2026-09-06)

- `contDiff_iteratedCoordDerivX_of_le` — the fold at `C^{|γ|+n} ⟹ C^n`.
- `coordDerivX_comm_of_le` — Clairaut at `C^2`, the sharp hypothesis for two derivatives.
- `coordDerivX_comm_iterate_of_le`, `coordDerivX_comm_foldr_of_le`,
  `coordDerivX_comm_iteratedCoordDerivX_of_le` — commuting one derivative past an iterate, a fold,
  and `∂_x^γ`, each at two orders above the degree crossed.
- `iteratedCoordDerivX_add_single_of_le` — **peel one derivative at a finite order**,
  `∂_x^{γ+e_i} f = ∂_i (∂_x^γ f)` for `f ∈ C^N` with `|γ| + 2 ≤ N`.

**The budgets are Mathlib's Clairaut cost, not sharpness claims**: a swap at the top of a fold of
degree `D` needs `C^{D+2}`, so the peel-one identity lands one order above the `D + 1` derivatives
it mentions. Closing that would need an `n`-fold symmetry of `iteratedFDeriv`, which Mathlib does
not have; the cost is two velocity moments in the `ε`-limit budget of
`MATH-R9-limit-class-membership`. Promotion candidate: `PROM-R9-finite-order-coord-calculus`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The whole file is a promotion candidate for `Base/CoordSobolev`**, under promotion-ledger entry
  `M4`: every declaration is general `coordDerivX` calculus on `X d` with no field, mode or
  Fourier content. It travels with `coordDerivX_const_mul`, `iteratedCoordDerivX_clm` and the three
  `C^inf`-preservation lemmas, which are the rest of `M4`. Left here for now so that the slice-1
  module written to the promotion standard is not edited mid-stage.
- The `foldr`-level `private` scaffolding would be promoted too, since the multi-index lemmas
  cannot be proved without it; whether it stays `private` there is a promotion-time decision.
