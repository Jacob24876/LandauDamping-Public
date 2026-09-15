---
module_path: LandauDamping/Gevrey/GlobalClosure/EnerModulus.lean
import_path: LandauDamping.Gevrey.GlobalClosure.EnerModulus
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
tags:
  - bootstrap-quantities
  - continuity
  - energy
  - gevrey
  - carrier
  - landau-damping
---

# Two sufficient conditions for `GlobalDataEner.hmod`

`GlobalDataEner`'s continuity field is `LandauDamping.EnerModulus`, the weakest hypothesis
`lem:P14-pointwise-cont` can be proved from. Nothing in this repository proves it for an abstract
coefficient family; the bundle carries it, and register entry `DEC-P19-ener-modulus` records what is
owed. This module lands the two routes to it, so that a later packet has a choice and neither of the
two landed bodies of work is stranded.

No source label: both are sufficient conditions for a hypothesis, not source statements. The
labelled statement they serve is `lem:P14-pointwise-cont`, on
`landaudamping_gevrey_bootstrapcontinuity_energy.md`.

## Main theorems

- `enerModulus_of_xast_curve` — the **superseded bundle form**, as a theorem: an `X_*`-continuous
  curve whose increments dominate the coefficient family's, through
  `lem:P14-Xast-domination`'s constant, gives the modulus.
- `enerModulus_of_gevrey_continuity` — continuity in the **fixed-radius** Gevrey norm
  `gevreyNormBAt P P.lam1` gives the modulus, since `lam P t < P.lam1` on the forward half-line.

## Mathematical role

`enerModulus_of_xast_curve` is the block that used to sit inside `continuousOn_gevreyNormB_curve`,
extracted: `‖x t − x t₀‖ → 0` by continuity of the curve, scaled by the domination constant, and
`squeeze_zero_norm'` against `hdiff`. Its purpose is that **nothing is stranded**.
`gevreyNormB_le_xastNorm` / `gevreyNormB_le_xastNorm_of_carrier` and the whole of
`Gevrey/XastBridge/` keep a live consumer, and P16c's `globalDataEner_of_linearized_gwp` plan
remains buildable *through* this lemma instead of directly.

`enerModulus_of_gevrey_continuity` is the branch the endgame study suggested, delivered as a
sufficient condition rather than as the field. It discharges in advance the observation that
continuity for the closure has to be proved in the Gevrey norm and not in `X_low`: a later packet
may prove the modulus at the one time-independent radius `λ₁` and get the moving-radius form for
free, off `gevreyNormB_le_gevreyNormBAt_lam1`.

**Why the `X_*` route is a sufficient condition and not the field.** It is strictly stronger than
the modulus — it supplies a rate `C·‖x t − x t₀‖` where only convergence to `0` is used — and it
drags in a `RegularizedVP` object plus three parameters (`M_x`, `r_*`, `s_*`) that occur nowhere
else in `GlobalData`. That asymmetry is the measurement behind `DEC-P19-ener-modulus`.

## Compatibility notes

The arithmetic incompatibility recorded by `MATH-P16c-quadratic-budget` —
`gevreyNormB_le_xastNorm`'s `hqM : q ≤ M` forces `⌊P.m⌋ ≤ M_x` while the quadratic bundle is at
`M_x = 0` — is **unchanged** by this reorganization. What changes is that it is now off the critical
path: nothing the bundle needs goes through `enerModulus_of_xast_curve`, so the incompatibility
blocks nothing, and it would still block anyone routing a quadratic-headline curve through this
lemma. That entry is restated, not closed.

## Interval and regime

The forward half-line `Set.Ici 0` throughout. `enerModulus_of_xast_curve`'s constant
`xastDomConst d q P rstar sstar` is bound outside the time and multi-index quantifiers, i.e. it is
uniform in `t`, `u` and `α`.

## Downstream users

None on the critical path by design — these exist to be *available* to whichever packet constructs a
`GlobalDataEner` from a solution. `Gevrey/XastBridge/Domination.lean`'s consumer is
`enerModulus_of_xast_curve` (it used to be `GlobalDataEner.hdiff`).

## Deferred tasks

- Neither route is discharged at an actual solution; that is `DEC-P19-ener-modulus`.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

One new declaration, a strict generalization of a landed one:

- `enerModulus_of_gevrey_continuity_at` -- `enerModulus_of_gevrey_continuity` with the fixed
  dominating radius freed from `P.lam1` to any `mu` with `lam P t <= mu` on `Set.Ici 0`. The
  landed statement is now its `mu := P.lam1` instance, proved in two lines and unchanged in type.

Nothing in the argument ever used `lambda_1` itself: `gevreyNormBAt_mono_lam` needs only
`lam P t <= mu` and the finiteness guard at `mu`. Freeing the radius is what lets a caller whose
Gevrey envelope lives strictly **below** `lambda_1` still reach the modulus. The solution carrier
of `Limit/Existence/Gevrey/` is exactly such a caller: at the single exponent `P.s` it has no
envelope at `lambda_1` itself to spend, and `mu := lam P 0` serves it
(`LandauDamping/Limit/GlobalData/ModulusSolution.lean`).
