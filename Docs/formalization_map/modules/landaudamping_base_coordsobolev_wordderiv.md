---
module_path: LandauDamping/Base/CoordSobolev/WordDeriv.lean
import_path: LandauDamping.Base.CoordSobolev.WordDeriv
namespace: CoordSobolev
dependency_layer: FunctionSpaces
status: production
tags:
  - coordinate-derivative
  - multi-index
  - word-derivative
  - iterated-fderiv
  - clairaut
  - sup-norm
  - ell-two
  - d1-promotion-candidate
---

# Word derivatives, and the sup-norm / `ell-2` bridge for `iteratedCoordDerivX`

Identifies the repo's multi-index coordinate derivative `CoordSobolev.iteratedCoordDerivX` on
`Geometry.X d = Fin d -> R` (Mathlib's Pi **sup** norm) with Mathlib's `iteratedFDeriv` on
`EuclideanSpace R (Fin d) = PiLp 2 fun _ => R` (the **ell-2** norm), tested on coordinate
directions.

**No `alignment:` rows.** Generic calculus with no source label; the P07 label it serves is
`eq:P07-leibniz`, whose rows live on `Base/CoordSobolev/Leibniz.lean` and
`Gevrey/Background/Identity/Leibniz.lean`.

## Multi-index realization and the norm domination (added for P11 item 11a)

**Why the forward direction only.** The reverse bound
`|iteratedFDeriv m F| <= C sum_{|beta| = m} |d^beta F|` is a supremum over ALL unit vectors rather
than over basis words and is false without a dimensional constant; it is deliberately absent. The
consequence, measured at the P11 item-11a attempt, is that an estimate must be carried on
`iteratedFDeriv` and then *pushed down* to the coordinate norms -- never pulled back up. That is the
direction P11 items 9 and 10 are stated in, and this pair is what connects them to the
`iteratedCoordDerivX`-defined Sobolev norms of `Base/CoordSobolev.lean` and `FiberSobolev/`.

## Main definitions

- `wordCoordDerivX` -- differentiate once along each letter of a word `jw : Fin N -> Fin d`, **last letter innermost**. The order is fixed to match `iteratedFDeriv_succ_apply_right`, so the induction needs no reindexing. Total and junk-tolerant.
- `toEuclid` -- the change of norm `X d` to `EuclideanSpace R (Fin d)`, as a **continuous linear equivalence**. The two are the same carrier; on a finite product sup and ell-2 are equivalent norms.

## Main theorems

- `wordCoordDerivX_zero`, `wordCoordDerivX_succ_last`, `contDiff_wordCoordDerivX` -- the recursion and smoothness preservation.
- `iteratedFDeriv_succ_apply_right_dir` -- peel the innermost direction off `iteratedFDeriv` at a **fixed** direction tuple. Mathlib's `iteratedFDeriv_succ_apply_right` leaves the inner object as the `E ->L F`-valued derivative applied afterwards; commuting the evaluation map past it (`ContinuousLinearMap.iteratedFDeriv_comp_left`) produces the directional derivative an induction needs.
- `wordCoordDerivX_eq_iteratedFDeriv` -- the word derivative **is** `iteratedFDeriv` on the word's directions. A pure change of spelling: no Clairaut, no norm change.
- `card_filter_word_succ` -- the multiplicity bookkeeping for peeling a word's last letter.
- `wordCoordDerivX_eq_iteratedCoordDerivX` -- the word derivative **is** the multi-index derivative at the word's coordinate-multiplicity vector. **This is the Clairaut step.**
- `toEuclid_apply_coord`, `toEuclid_symm_apply_coord`, `toEuclid_single` -- coordinates and coordinate directions correspond.
- `iteratedFDeriv_comp_toEuclid` -- **the norm bridge, in one Mathlib rewrite** (`ContinuousLinearMap.iteratedFDeriv_comp_right`).
- `contDiff_comp_toEuclid` -- smoothness transports across the change of norm.
- `iteratedFDeriv_euclid_eq_iteratedCoordDerivX` -- **the headline**: Mathlib's iterated Frechet derivative on the ell-2 frequency space, tested on a word of coordinate directions, is the repo's multi-index coordinate derivative on the sup-normed carrier.

- `exists_word_of_multiplicities` -- **every multi-index is the multiplicity vector of some word**: for every `beta : Fin d -> N` there is a word of length `sum_j beta j` in which each letter `k` occurs exactly `beta k` times. Proved by peeling one letter at a time, which is exactly the recursion `card_filter_word_succ` describes -- pick any `j0` with `beta j0 > 0`, realize `beta - e_{j0}` inductively, append with `Fin.snoc`. No list detour and no `count`/`card_filter` bridge is needed.
- `norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` -- **the forward norm domination** `|d^beta_coord (F . toEuclid) x| <= |iteratedFDeriv R (sum_j beta j) F (toEuclid x)|`, from the word realization, `iteratedFDeriv_euclid_eq_iteratedCoordDerivX`, and the fact that the basis vectors are unit (`PiLp.norm_single`), so the multilinear operator bound loses nothing. This is what lets P11 items 9 and 10 -- both stated on `iteratedFDeriv` -- be used against the `iteratedCoordDerivX`-defined Sobolev norms.

## Mathematical role

P07's `lem:P07-identity` needs `Phi_alpha` identified with `d^alpha_xi (i xi f-hat-0)`, where the
Leibniz rule is proved on the sup-normed carrier and the frequency variable is ell-2. This module is
that identification; `Gevrey/Background/Identity/Leibniz.lean` applies it.

## Downstream users

`Gevrey/Background/Identity/Leibniz.lean`.

## Compatibility notes

**Two ingredients, and only one of them costs smoothness.** The norm half is a single Mathlib
rewrite -- sup and ell-2 on a finite product induce the same topology, so the change of norm is a
continuous linear equivalence and differentiability is the same notion, not a different one. The
word-to-multi-index half is **Clairaut**, and it is what forces `ContDiff R inf`: the repo's
commutation chain (`PullbackField/ChainRule.lean`) is stated at `inf` throughout.

**That is not routable around inside Mathlib.** Mathlib has permutation symmetry of
`iteratedFDeriv` only for *analytic* functions (`ContDiffAt.domDomCongr_iteratedFDeriv`, hypothesis
`ContDiffAt k omega f x`); at second order alone it has `ContDiffAt.isSymmSndFDerivAt`. A
finite-order `C^n` version of the repo's chain is a separate development -- register entry
`MATH-P07-normseam` carries it.

## Deferred tasks

- **`MATH-P07-normseam`**: the residue is finite-order Clairaut. Every statement here that carries
  `ContDiff R inf` does so only through `wordCoordDerivX_eq_iteratedCoordDerivX`; the other two
  ingredients hold at the order actually being differentiated.
- Promotion (register entries `M-batch`, `M-4-pile`): generic `coordDerivX`/`iteratedFDeriv`
  calculus with no field, mode, Fourier or Landau-damping content. Travels with `M4`, like
  `Base/CoordSobolev/Leibniz.lean` beside it.
- No `sorry`/`admit`/`axiom`.
