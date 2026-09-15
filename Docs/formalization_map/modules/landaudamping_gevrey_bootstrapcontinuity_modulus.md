---
module_path: LandauDamping/Gevrey/BootstrapContinuity/Modulus.lean
import_path: LandauDamping.Gevrey.BootstrapContinuity.Modulus
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
tags:
  - bootstrap-quantities
  - continuity
  - energy
  - gevrey
  - landau-damping
---

# The modulus of continuity `lem:P14-pointwise-cont` consumes

`Ener_ε`'s coefficient family `fcoeff` is an abstract input with no function space attached, so
`lem:P14-pointwise-cont` needs *some* hypothesis saying that it varies continuously. This module
names that hypothesis, and the fixed-radius surrogate norm the alternative route to it is stated in.

No source label: `EnerModulus` is the source's term `I(t) → 0`, which the source states in prose
inside a proof rather than as a numbered statement, and the two norm helpers are definitional.
The labelled statements that consume this file are on
`landaudamping_gevrey_bootstrapcontinuity_energy.md`.

## Main definitions

- `gevreyNormBAt` — `gevreyNormB` with the Gevrey radius a free argument, so that the *fixed*
  radius `λ₁` names a genuine time-independent norm.
- `EnerModulus` — the modulus-of-continuity predicate: for every base point of `[0, ∞)` and every
  admissible multi-index, `gevreyNormB P t (fcoeff t α − fcoeff t₀ α) → 0` as `t → t₀` within
  `[0, ∞)`.

## Main theorems

- `gevreyNormBAt_def`, `gevreyNormBAt_nonneg` — unfolding and nonnegativity.
- `gevreyNormB_eq_gevreyNormBAt` — the landed `gevreyNormB P t` **is** `gevreyNormBAt P (lam P t)`,
  by `rfl`. This is why the new definition costs nothing: no landed statement changes.
- `gevreyNormBAt_mono_lam` — monotonicity in the Gevrey radius, with the finiteness guard on the
  dominating side.
- `gevreyNormB_le_gevreyNormBAt_lam1` — the time-dependent surrogate norm is dominated by the
  fixed-radius one at `λ₁`, for `0 ≤ t`.
- `enerModulus_mono` — the modulus at a higher multi-index degree implies it at a lower one.

## Mathematical role

Reading `continuousOn_gevreyNormB_curve`'s proof shows that the superseded bundle triple
`(x, hxcont, hdiff)` — an `X_*`-valued curve, its continuity, and an increment domination — was
consumed at **exactly one place**, to produce exactly one statement: the `Tendsto` above. Nothing
else in `BootstrapContinuity/Energy.lean` mentioned the curve. `EnerModulus` is that statement,
quantified over the base point and the multi-index, so it is the weakest hypothesis the three
consumers can be proved from and therefore the easiest for a later packet to discharge from an
actual solution. Register entry `DEC-P19-ener-modulus` records the measurement and the gate answer.

`gevreyNormBAt` exists for the *other* route. `gevreyNormB P t a` evaluates the `𝖡` weight at the
time-dependent radius `lam P t`; freezing the radius at `P.lam1` gives a genuine norm, and
`lam P t < P.lam1` on the forward half-line (`lam_lt_lam1`, one landed lemma) makes the frozen norm
dominate the moving one. That is the whole legitimacy of proving the modulus in a fixed Gevrey norm,
and it is what `enerModulus_of_gevrey_continuity` uses.

`gevreyNormBAt_mono_lam`'s finiteness hypothesis sits on the **dominating** side and is not
optional: `ENNReal.toReal ⊤ = 0`, so without it the larger-radius side could read its junk value `0`
while the smaller-radius side is positive, reversing the inequality. Same shape as
`Limit.sobolevNormQ_mono_exponent`.

## Interval and regime

`EnerModulus` and `gevreyNormB_le_gevreyNormBAt_lam1` live on the forward half-line `Set.Ici 0`,
which is where `lam P t < P.lam1` holds and the only regime P14 uses. `gevreyNormBAt` and
`gevreyNormBAt_mono_lam` are at an arbitrary real radius.

## Downstream users

`Gevrey/BootstrapContinuity/Energy.lean` (all three consumers),
`Gevrey/GlobalClosure/Data.lean` (`GlobalDataEner.hmod`), and
`Gevrey/GlobalClosure/EnerModulus.lean` (the two sufficient conditions).

## Compatibility notes

⚠ The order of the difference in `EnerModulus` is `fcoeff t α − fcoeff t₀ α`, matching the
superseded `hdiff`'s `fcoeff t α − fcoeff u α` at `u := t₀` and `abs_gevreyNormB_sub_le`'s `a − b`
slot at `a := fcoeff t α`. A swap is invisible to the type checker — `weightedCoeffSq_neg` makes
both versions true — but would misalign the `le_trans` in `continuousOn_gevreyNormB_curve`.

## Deferred tasks

- A proof of `EnerModulus` from a solution of the regularized equation is owed by a later packet;
  register entry `DEC-P19-ener-modulus`.
