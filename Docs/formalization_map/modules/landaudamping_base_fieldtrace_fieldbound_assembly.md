---
module_path: LandauDamping/Base/FieldTrace/FieldBound/Assembly.lean
import_path: LandauDamping.Base.FieldTrace.FieldBound.Assembly
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
alignment:
  - label: prop:P00A-field-WNinf-x
    declaration: field_WNinf_bound
    status: proved
    divergence: the packet writes sup over 0 <= t <= T of the W^{N,inf}_x norm; Lean
      binds the constant outside the time quantifier and states the bound for every
      t in Icc 0 T, which is the constants-uniform-by-type reading of the same
      inequality. The data hypothesis is the M008.a bundle (fibre measurability plus
      MixedCoeffL2) rather than the packet's bare h in L^2, inherited from
      densityTrace_bound. The norm is ENNReal-valued, so the right-hand side is
      ENNReal.ofReal (C * mixedL2Norm a); finiteness is the corollary, not the
      statement. The kernel-decay hypothesis eq:P00A-W-assumption is kept literal as
      hW, and its side condition gamma_W >= 0 is retained but unused.
  - label: eq:P00A-field-WNinf-x
    declaration: field_WNinf_bound
    status: proved
    divergence: the displayed inequality of the proposition above; one label, one
      declaration, the two rows differing only in which of the packet's two labels
      they cite. Same divergences apply.
  - label: eq:P00A-field-difference
    declaration: field_sub
    status: partial
    divergence: the labelled display is the quantitative pullback estimate, sup over
      t of the W^{N,inf}_{z,v} norm of F[h1] - F[h2] bounded by C times the L^2 norm
      of h1 - h2. This module proves only its linearity half, that the field is
      subtractive in the data (M013), which is what the packet's own sentence
      "the map h -> F[h](t) is linear" asserts before drawing the estimate as a
      consequence. The norm half is slice 9's pullbackField_lipschitz_diff, where
      this label should also be cited.
tags:
  - field-trace
  - field-bound
  - sup-sobolev
  - sobolev-bound
  - linearity
  - d1-quarantine
  - landau-damping
---

# The field `W^{N,inf}_x` bound, linearity, and the `H^N_x` density norm

P00A's `M010.f`/`M013`/`M006`/`M007`. Seventeen declarations, arriving with Phase 4 Stage 5
slice 8, and **the stage's physical-space deliverable**:

    sup_{0 <= t <= T} ||E_eps[h](t)||_{W^{N,inf}_x}  <=  C_{eps,N,T,W} ||h||_{L^2}.

## Main definitions

- `densityHNormSq` -- **`M006`**, the periodic `H^N_x` Sobolev norm squared of the density trace,
  `sum_k (1+|k|^2)^N ||rhohat_eps(t,k)||^2`.

## Main theorems

- `iteratedCoordDerivX_clm` -- **`M010.f` infrastructure**: a continuous linear map commutes with
  the iterated coordinate derivative on a `C^inf` function.
- `field_contDiff` -- **`M010.f` export**: the vector field is `C^N` for every `N`.
- `field_WNinf_bound` -- **`prop:P00A-field-WNinf-x`, `eq:P00A-field-WNinf-x`**. The deliverable.
- `densityTrace_sub`, `fieldCoeff_sub`, `field_sub` -- **`M013`**, linearity in the data.
- `densityHNorm_summand_nonneg`, `densityHNormSq_nonneg` -- `M006` API.
- `summable_densityHNorm_summand_of_le` -- `M006`'s abstract finiteness handle.
- `densityTrace_HN_bound` -- **`M007`**, the quantitative `H^N_x` bound.

Three `C^inf`-preservation helpers were `private` when the module landed and are **public since
slice 9**, whose `PullbackField/ChainRule` is built out of them (they are the source's
`contDiff_coordDerivX_gen`, `contDiff_iterate_coordDerivX_gen` and `contDiff_foldr_iterate`, stated
there rather than here; slice 9 drops the `private` instead of duplicating three proofs, the import
direction `PullbackField` to `FieldBound` being the source's own):

- `coordDerivX_contDiffInf` -- one coordinate derivative preserves `C^inf`.
- `coordDerivX_iterate_contDiffInf` -- iterating one axis preserves it.
- `foldr_coordDerivX_contDiffInf` -- the multi-index fold preserves it.

Three helpers remain `private`:

- `coordDerivX_clm_comm` -- a CLM commutes with one coordinate derivative.
- `coordDerivX_iterate_clm_comm` -- with the iterated single-axis derivative.
- `foldr_coordDerivX_clm_comm` -- with the fold.

## How the bound closes: three reductions, none of them an estimate

1. **Vector to components.** `iteratedCoordDerivX_clm` at `Phi = ContinuousLinearMap.proj j`.
   This is why `field_contDiff` has to exist *before* the bound rather than after it -- the
   commutation needs `C^inf`, which is `M010.e.i`, not a consequence of the bound.
2. **Series to majorant.** The `M010.e.ii` identity, `norm_tsum_le_tsum_norm`, the per-mode bound
   `M010.c` under the sum, and `M010.d`'s summability.
3. **Aggregation.** The `k`-sum `H m = sum_k Phi(k) (2 pi)^{-d/2} |k|^m` contains no `a` and no
   `t`, so `||h||_{L^2}` factors out; `max_{|beta| <= N}` becomes `sum_{m <= N} H m` by
   monotonicity, and `pi_norm_le_iff_of_nonneg` lifts the component bound back to the vector.

The constant is `Cdim d . C_W . C_{L3} . sum_{m <= N} H m + 1`. **The `+1` is not slack for its own
sake**: it makes `C > 0` without a case split on whether `H` vanishes, which it can in degenerate
dimensions.

**Uniformity.** `C` is bound outside `a` and `t` and depends on `d, eps, q, gamma_W, C_W, T, N`
only. It is **not** uniform in `eps`, exactly as the packet's opening paragraph insists.

## Label-table correction: two labels here, not four

The Stage-5 blueprint assigned **three** labels to `field_WNinf_bound`, the third being
`eq:P00A-main-field-bound`. Opening that label (P00A line 19) shows a different statement:

    sup_{0<=t<=T} ||F_eps[f](t)||_{W^{N,inf}_{z,v}} <= C ||f||_{L^2},   F_eps[f](t,z,v) = E_eps[f](t,z+tv),

the **phase-space** bound on the *pullback* -- character for character the same display as
`eq:P00A-main-pullback-field` (line 214). It belongs to slice 9's `pullbackField_WNinf_bound`; it is
the packet's headline restatement of the pullback proposition, not of the physical-space one. **No
row for it here.**

`eq:P00A-field-difference` (line 230) is likewise a pullback statement, and an *estimate*:
`sup_t ||F[h1] - F[h2]||_{W^{N,inf}_{z,v}} <= C ||h1-h2||_{L^2}`. `M013` gives only its linearity
half, so its row here is `partial` with the missing half named; the `proved` row belongs against
slice 9's `pullbackField_lipschitz_diff`.

**Third label-table correction in Stage 5, and the third found the same way** -- by opening the
label rather than reading the citation. The others were `eq:P00A-pullback-field` (omitted from the
table entirely, found at slice 1) and `eq:P00A-field-fourier` (belongs to `fieldCoeff`, not to
`field`).

## `M006`/`M007` carry no rows at all

The `H^N_x` density Sobolev norm has **no P00A label**: the packet's 24 labels are enumerated in the
blueprint and every one is accounted for elsewhere. The content is here because the source puts it
here -- it is the object `L6`/`lemma_006` needs -- and the source's docstring cites
`lem:P04-J-trace`, which is a **different packet**. No `alignment:` row is emitted against a
foreign packet's label; the row is created when P04 is migrated, against `densityTrace_HN_bound`.

**CORRECTED 2026-08-28, at the P20 barrier items 5-6 landing.** The sentence above generalized a
local decision into a project rule that this repository does not in fact follow, and the deferral
`LBL-p04-trace` inherited the overstatement. Foreign-packet rows are routine here through the
per-row `source:` override (`Docs/formalization_map/README.md`): `Base/FieldTrace/Defs.lean`'s page
carries `p11` rows, `FiberSobolev/HeatConv.lean`'s a `p00a` row, `Base/GevreySymbol/MomentSup.lean`'s
a `p14` row. `Limit/Existence/Barrier/Cancellation.lean` now carries the first P04 row,
`lem:P04-S-basic` against `Limit.coeffPairing_Seps_symm`, and `scripts/check_labels.py` verifies it
against the real P04 tex like any other. **What is still owed here is unchanged and is still owed:**
no row exists against `lem:P04-J-trace` for `densityTrace_HN_bound`, and writing one now needs only
that the label be opened and its divergence written -- not that P04 be migrated. `LBL-p04-trace`
stays open and its trigger was retargeted to that row.

`M007`'s side condition is `d + 2N < 2q`, strictly stronger than `M010`'s `d < 2q`, because the
`(1+|k|^2)^N` weight must be absorbed too. The net polynomial exponent `2N - 2q <= 0` then makes the
polynomial factor `<= 1` at **every** `k`, the origin included, so unlike `M010.d` there is no
punctured-lattice split anywhere in `M007`.

## Migration notes

- **`|k|^2 = latticeNorm k ^ 2`** in place of `latticeFreqSq k`, and `|k| = latticeNorm k` in place
  of `Real.sqrt (latticeFreqSq k)`. In `M007` this **deletes the source's `hrsq` step** outright:
  the source introduces `r = sqrt (latticeFreqSq k)` and then needs `r ^ 2 = latticeFreqSq k` to
  move between the magnitude and its square, whereas here the square is what the weight is written
  with.
- **`densityTrace_sub` evaluates the fibre at `t . latticeToEuclidean k`**, not at the source's
  `fun i => t * k i`. Stage 4 typed `densityTrace` through `EuclideanSpace`, and `Jeps_sub`'s
  frequency argument follows; the source's `X d`-shaped point does not typecheck here. Same real
  point, and the only place in slice 8 where the `X d`/`EuclideanSpace` seam surfaces.
- **`hgamma_W : 0 <= gamma_W` is unused** by `field_WNinf_bound`, retained as `_hgammaW`. The
  packet does state it when introducing the kernel-decay assumption, so the hypothesis is faithful;
  `L4` simply holds for every real exponent, so the proof never consults it. **Sixth unused source
  hypothesis in Phase 4**, and the binder is kept because slice 9 threads the signature through.
- **`positivity` is avoided near `latticeNorm k ^ m`** for general `m` (see `Termwise`). It is
  retained where the exponent is literally `2`, which it handles.
- `ContDiff R inf` rather than the source's `(top : ENat)`, the same value under the coercion.

## Downstream users

Slice 9 entirely. `field_WNinf_bound` is the input to `pullbackField_WNinf_bound` (`L7`/`M011`),
`field_contDiff` supplies the regularity for the chain rule and for
`shiftedDiv_pullbackField_eq_zero` (`L8`/`M012`), and `field_sub` is the linearity half of
`pullbackField_sub`/`pullbackField_lipschitz_diff` (`L9`). `densityTrace_HN_bound` is consumed by
P04, not by this packet.

## Compatibility notes

- Imports `Mathlib` and slice 8's `Termwise`.
- **The constant inherits slice 6b's `c_d`-free `CepsHonest`** through `densityTrace_bound`, so a
  reader comparing against the source finds one `(sqrt c_d)^{-1}` fewer. It is `1` in this
  framework, not dropped.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 1008-1498 at
  TestProject tag `phase4-reference` (`d806e17`), modulo the deviations above.

## The same three facts at a finite order (2026-09-06)

- `coordDerivX_contDiff_of_le` — one coordinate derivative costs exactly one order.
- `coordDerivX_iterate_contDiff_of_le` — an `m`-fold single-axis iterate costs `m` orders.
- `foldr_coordDerivX_contDiff_of_le` — a fold costs the total degree it carries over the list.
- `iteratedCoordDerivX_clm_of_le` — a continuous linear map commutes with `∂_x^β` at `C^{|β|}`;
  no Clairaut is used, so this budget is sharp.

Added when item (a) of `MATH-R9-limit-class-membership` finitized `FieldTrace.S3RegX`; the `C^∞`
statements above are unchanged and remain what the regularized workflow uses. Promotion candidate:
`PROM-R9-finite-order-coord-calculus`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`eq:P00A-field-difference` must be cited again in slice 9**, against
  `pullbackField_lipschitz_diff`, with a `proved` row. The `partial` row here is deliberately not
  the end of that label's story.
- **`eq:P00A-main-field-bound` is now unclaimed** and belongs to slice 9's
  `pullbackField_WNinf_bound`. Recorded in the blueprint's label table as a correction.
- **Not a promotion candidate**: every statement mentions `field`, `fieldCoeff` or `densityTrace`.
  `iteratedCoordDerivX_clm` and its six helpers are the exception -- they are pure `coordDerivX`
  calculus with no field content and belong with `Base/CoordSobolev.lean`; noted in the promotion
  ledger against `M4`.
