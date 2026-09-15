---
module_path: LandauDamping/Gevrey/Nonlinear/Decomposition/ShearSum.lean
import_path: LandauDamping.Gevrey.Nonlinear.Decomposition.ShearSum
namespace: LandauDamping.Nonlinear
dependency_layer: FunctionSpaces
status: production
tags:
  - mixed-l2
  - discrete-young
  - cauchy-schwarz
  - shift-invariance
  - ennreal
  - toreal-top-trap
  - tonelli
  - promotion-candidate
  - functionspaces
---

# The sheared `l^1 * l^2_k L^2_eta -> l^2_k L^2_eta` estimate

The `l`-sum estimate Step 3 of `lem:P08-L2` runs on (tex 1920-1937). With `Y = (k-l, eta - tl)`:

```
|Phi(X)| <= sum'_l H_l |Psi(Y)|   ==>   Phi in l^2_k L^2_eta  and  ||Phi|| <= (sum_l H_l) ||Psi|| .
```

This is the tex's "take `l^2_k L^2_eta`-norms and apply Minkowski's inequality in the `l`-sum
together with the shift invariance `||G(.-l, .-tl)|| = ||G||` --- these are exactly facts (a) and
(b) of Packet P05's `formal` list, i.e. translation invariance of Lebesgue measure on `R^d` and the
discrete Young inequality `l^1 * l^2 -> l^2`". It carries **no source label of its own** and hence
no `alignment:` row: the labelled statement is `lem:P08-L2`, recorded on
`landaudamping_gevrey_nonlinear_decomposition_l2.md`.

## Main theorems

- `enorm_ofReal_of_nonneg` -- `||(x : C)||_e = ENNReal.ofReal x` for `0 <= x`.
- `ennRpowHalf_sq`, `ennSq_rpowHalf` -- `(x^{1/2})^2 = x` and `(x^2)^{1/2} = x` in `[0,infinity]`,
  unconditionally.
- `ennTsum_weighted_sq_le` -- **weighted Cauchy-Schwarz on the lattice**,
  `(sum' H_l g_l)^2 <= (sum' H_l)(sum' H_l g_l^2)`.
- `ennMixedL2_enorm_shearConv_le` -- the sheared convolution bound in `[0,infinity]`, total.
- `memLp_summable_and_mixedL2_le_of_ennMixedL2_le` -- the single conversion to `R`, with both
  finiteness clauses in **conclusion** position.
- `memLp_summable_and_mixedL2_le_of_enorm_le_shearConv` -- the real-valued form Step 3 consumes.

## Mathematical role

### Weighted Cauchy-Schwarz, not Minkowski

`ennTsum_weighted_sq_le` splits `H = sqrt(H) . sqrt(H)` and applies
`CylinderFourier.ennL2_tsum_mul_le` (discrete Cauchy-Schwarz, itself Hoelder against
`Measure.count`). That produces two square roots of `sum H`, which recombine to the single factor
`Xi_eps(t)` the tex's constant carries. **The conclusion is the tex's, with the same constant**;
only the internal route differs, and it needs no countable Minkowski inequality -- in particular it
does not need `MeasureTheory.eLpNorm_two_tsum_le` (`Base/CountableMinkowskiL2.lean`), which is
indexed by `N` and would have needed a reindex of `Fin d -> Z`.

### Both invariances the tex names, and both were already available

The `eta`-shear invariance is
`CylinderFourier.Internal.EuclideanVelocity.lintegral_norm_sq_sub_right` (hypothesis-free, through
`lintegral_sub_right_eq_self`) and the `k`-shift invariance is the `tsum` reindex along
`Equiv.subRight`. Tonelli in between is `MeasureTheory.lintegral_tsum`.

### Everything runs in `[0,infinity]`, and the one conversion carries its own finiteness

`ennMixedL2_enorm_shearConv_le` is total: `tsum` and `lintegral` in `[0,infinity]` need no
summability, so `enorm_tsum_le_tsum_enorm` is unconditional there and **no consumer carries an
absolute-convergence hypothesis for the `l`-sum it is majorizing**. This is gate G6-A's discipline,
the same as `AnalysisBase`'s `Cylinder/Trilinear/EnnEstimate.lean` (which until 2026-08-10 was this
repository's own `Nonlinear/Trilinear/EnnCore.lean`).

`memLp_summable_and_mixedL2_le_of_ennMixedL2_le` is the converse of
`CylinderFourier.ennMixedL2_enorm_ne_top_and_eq` (item 44), which needs the two clauses as
hypotheses. A majorant argument needs them **produced**: `mixedL2` is
`sqrt(sum' k, (eLpNorm .).toReal^2)` and returns `0` on either junk branch (`toReal top = 0`; a real
`tsum` of a non-summable family is `0`), so `mixedL2 a <= C` alone is satisfiable with `a` outside
the space. `sum' k (eLpNorm (a k) 2)^2 <= (ofReal C)^2 < top` forces every fibre norm finite and the
family of squares summable, and both land in the conclusion.

## Downstream users

`Gevrey/Nonlinear/Decomposition/L2.lean` -- `BLw_memL2` and `B_field_mul_memL2` both close through
`memLp_summable_and_mixedL2_le_of_enorm_le_shearConv`. There is no other consumer.

## Compatibility notes

`ennMixedL2_enorm_shearConv_le` takes a `C`-valued `Psi` with `AEStronglyMeasurable` fibres and folds
the `||.||_e` in, rather than taking an `[0,infinity]`-valued family with `AEMeasurable` fibres. That
is deliberate: the shifted fibre `eta |-> Psi (k-l) (eta - c)` is `AEStronglyMeasurable` by
`AEStronglyMeasurable.comp_measurePreserving` against `measurePreserving_sub_right`, and
`AEStronglyMeasurable` is exactly what `MemLp` supplies at the call site; the `[0,infinity]`-valued
form would need the measure-preserving transfer stated for `AEMeasurable`, which Mathlib carries only
as `MeasurePreserving.aemeasurable_comp_iff` with a `MeasurableEmbedding` side goal.

The lattice weight `H` is `[0,infinity]`-valued in the `[0,infinity]` lemma (with `top` allowed) and
real-valued-nonnegative-summable in the `R` lemma, converted by
`ENNReal.ofReal_tsum_of_nonneg`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. Covered transitively by
  `#print axioms LandauDamping.Nonlinear.BLw_memL2` in `Meta/AxiomsAudit.lean`; this module declares
  nothing that carries a source label, so it has no probe of its own.
- **Promotion candidate.** Nothing here mentions a Landau-damping object: every statement is about
  `ennMixedL2`/`mixedL2` on `(Fin d -> Z) -> EuclideanSpace R (Fin d) -> C` with an arbitrary shear
  vector `t . latticeToEuclidean l`. It belongs in `AnalysisBase` beside
  `CylinderFourier.fiberL2_sub_right`, and travels with `Base/MixedL2Sum.lean`'s batch. It is here
  because item 68 is its only consumer. Filed as an `evidence` line on `M-batch`, the batch carrying
  `Base/MixedL2Sum.lean`.
  <a id="PROM-P08-enncore"></a>⚠️ **It could not travel alone, and as of 2026-08-10 it can.** Until
  that date this bullet read: "`fiberL2` and `mixedL2` are already in `AnalysisBase`
  (`Trilinear/FiberNorm.lean`), but `ennL2`, `ennFiberL2` and `ennMixedL2` -- which every statement
  here is *about* -- are still LandauDamping-local, in
  `Gevrey/Nonlinear/Trilinear/EnnCore.lean:79-89`. So this module can only be promoted together with
  those three definitions, i.e. with `PROM-P08-enncore`. Promote both or neither; promoting this one
  alone would leave it referring to names that do not exist in the target." (The omission of that
  caveat until the item-68 audit is itself worth keeping on the record.)
  **`PROM-P08-enncore` is now delivered and closed.** The whole of
  `Gevrey/Nonlinear/Trilinear/EnnCore.lean` is
  `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/EnnEstimate.lean`, unchanged and under the same
  names, and this module's `import` was re-pointed at it in the same change. So `ennL2`, `ennFiberL2`
  and `ennMixedL2` **are** in the target, the "promote both or neither" prescription is withdrawn in
  that direction -- the dependency was always one-way, this module on those definitions and not the
  converse -- and **this module is unblocked**. It was deliberately not taken in the 2026-08-10 round
  trip, because it is `M-batch`'s item and that batch was not opened; it now sits at the front of it.
- `enorm_ofReal_of_nonneg`, `ennRpowHalf_sq` and `ennSq_rpowHalf` are three-line `ENNReal`
  bookkeeping facts that Mathlib does not carry in this exact shape; they are stated here rather
  than inlined so the `rpow`-then-`pow` round trip appears once.
