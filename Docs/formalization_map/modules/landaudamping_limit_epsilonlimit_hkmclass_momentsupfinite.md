---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentSupFinite.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentSupFinite
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - sobolev-embedding
  - velocity-moments
  - uniqueness
  - regularity
---

# The Sobolev sup trace at a retained moment, at a finite regularity budget

## Main theorems

- `coordDerivX_moment_of_le` — one coordinate derivative of a named moment is the next moment, at budget `|β| + 2 ≤ N`.
- `iteratedCoordDerivX_moment_of_le` — the naming equation read from a shifted base index, at budget `|β| + |γ| + 1 ≤ N`.
- `isVelocityMomentFamilyOn_shift_of_le` — the shifted family is again a velocity-moment family, at budget `|β| + q + 1 ≤ N`.
- `s3RegX_moment_of_le` — the order-`q` Sobolev bundle of the `β`-th weighted fibre, at budget `|β| + q + 2 ≤ N`.
- `sobolevWeight_mul_norm_moment_le_xlowNorm_of_le` — **the load-bearing one**: `⟨k,η⟩^{q₀}·‖H_β(k,η)‖ ≤ C_sup·‖H‖_{X_low}`, i.e. a `(k,η)`-uniform pointwise envelope at order `q₀`.
- `norm_moment_le_xlowNorm_of_le` — its unweighted corollary.

## Mathematical role

`HkmClass/MomentTrace.lean` derives a `(k,η)`-uniform pointwise bound on every retained moment from
`L²` data alone — but it asks for `ContDiff ℝ ∞` of the zeroth fibre. **No member of
`Limit.UnregClass` satisfies that.** `UnregClass.hareg` reads `ContDiff ℝ (⌊P.m⌋ + 2)` since
`MATH-R9-limit-class-membership` item (b1), and that finitization is not a weakening one can undo:
the `ε` limit's zeroth fibre is differentiable exactly as far as the retained moment range reaches,
so no `C^∞` witness exists anywhere in the system.

This module is the finite-order twin of that chain, end to end. Nothing about the mathematics
changes; the whole content is the derivative budget, and it is exact. At `N = Q + 2` — which is
`UnregClass.hareg`'s own budget, and `FieldTrace.S3RegX Q`'s Clairaut budget — the last row of the
table above reads `|β| + q ≤ Q`, i.e. **exactly the trace budget the statement already carries**.
So the finitization costs nothing at all: the `+2` that `S3RegX` was already paying for its fold
identity is the same `+2` this chain needs.

The weighted form is the one that matters. Its left-hand side is literally
`Limit.EnvBound q₀ (C_sup·‖H‖_{X_low}) (H β)` — a `(k,η)`-uniform *pointwise* envelope, as opposed
to the integrated `X_low` control the class states. `MATH-P15a-uniqueness-assembly` residual (b)'s
2026-08-29 narrowing says *"an `X_low` class supplies an INTEGRATED majorant and the interchange
wants a `(k,η)`-UNIFORM POINTWISE one, which is what the envelope class is and what `X_low` is
not"*. On the shortened range `|β| + q ≤ Q` that is **not so**, because `Limit.UnregClass` carries
the naming equations and the `S3` bundle alongside the integrated control, and the Sobolev sup
embedding is exactly the map between them.

## Compatibility notes

The shift chain here and `HkmClass/NamingShift.lean`'s
`EpsilonLimitSetup.iteratedCoordDerivX_limitMomentRep` solve the same *shape* of problem by two
different routes, and neither subsumes the other. This module works from a finite `ContDiff ℝ N`
hypothesis on the zeroth fibre plus the naming range, which is what a `Limit.UnregClass` member
supplies; `NamingShift.lean` works from the `ε`-limit family's own one-step differentiability
through `Limit.iteratedCoordDerivX_of_step`, which needs no regularity budget at all but is
available only at the limit. `NamingShift.lean`'s remark that the shift "canNOT go through
`isVelocityMomentFamilyOn_shift`, whose `hareg` is `ContDiff ℝ ∞`" refers to the `C^∞` original;
`isVelocityMomentFamilyOn_shift_of_le` here removes that obstruction for a *class* member, not for
the limit.

## Interval and regime

Every naming range `Q`, every regularity budget `N` meeting the row's condition, every trace order
`q` with `d < 2q`, every base index `β` with `|β| + q ≤ Q`, every lattice mode and every velocity
frequency; the Sobolev order `q₀ ≥ 0` is arbitrary and the intermediate order `p_mid` enters only
as the order of the `L²` datum the `L¹` half is bought from. No time, no horizon, no
regularization parameter.

## Downstream users

`HkmClass/PairLicense.lean`, which instantiates the weighted and unweighted forms at a member of
`Limit.UnregClass` and spends them on the ten `Limit.ShearSummable` fields of
`Limit.UnregDiffLicense` and on two of `Limit.CancelLicense`'s nine.

## Deferred tasks

None of its own.
