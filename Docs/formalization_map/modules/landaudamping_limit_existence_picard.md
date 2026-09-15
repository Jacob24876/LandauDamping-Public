---
module_path: LandauDamping/Limit/Existence/Picard.lean
import_path: LandauDamping.Limit.Existence.Picard
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-local
    declaration: regIterZero_duhamelMapZero
    status: partial
    divergence: "The invariant-ball step of the label's Picard-Lindelof argument, at `alpha = 0` and
      in the pointwise envelope rather than in `X_*`: the Duhamel map maps the iterate class to
      itself under the single smallness condition `S_in + C_rhs(T)(S).r <= S` on the window
      `[t0 - r, t0 + r]` about an arbitrary base time. The label instead invokes Picard-Lindelof in
      the Banach space `X_*` as a black box; that route is unavailable here because the envelope is
      a `Prop`, not a bundled complete normed space (`DEC-GB-xlow-space` branch (B1))."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - picard
---

# `LandauDamping/Limit/Existence/Picard.lean`

P20 Layer D, blueprint item 22: **the Duhamel map preserves the iterate class.**

Three sub-obligations, one per field of `Limit.RegIterZero`:

- `henv` — from the ball estimate and `intervalIntegral.norm_integral_le_of_norm_le_const`, with the
  bracket weight moved **inside** the time integral (it is a constant there), so the envelope of the
  integral is `|t - t0|` times the envelope of the integrand;
- `hlip` — from the same bound and `intervalIntegral.integral_interval_sub_left`: the increment of a
  Duhamel integral over `[t', t]` is bounded by `C_rhs . |t - t'|`, so the **output is Lipschitz in
  time with constant `C_rhs` whatever the input's `L` was**, which is why `L := C_rhs` is a fixed
  point of the construction;
- `hfib` — from `intervalIntegral.continuous_of_dominated_interval` at the constant dominator
  `C_rhs`.

## Main theorems

- `intervalIntegrable_regProfileRhsZero` — **blueprint item 23, discharged**: the integrand is
  continuous on a compact interval, hence interval-integrable on `t0..t` for every `t` in the
  window. This is `Limit.profile_duhamel`'s `hint` slot at the constructed iterate.
- `envBound_intervalIntegral` — **the weight passes inside the time integral**, because it is a
  constant there. This is the pointwise substitute for Minkowski's integral inequality, which an
  `L^2`-based route would need and which Mathlib does not have.
- `envBound_intervalIntegral_sub` — the same bound for an increment `int_{t'}^{t}`, which is what
  `hlip` needs.
- `regIterZero_duhamelMapZero` — **the maps-the-class-to-itself theorem.**

## Mathematical role

P20a Part A (`DEC-P20a-window-parameterization` branch (A-i), GATE P20a-B branch (B-i)) made every
statement here base-time general: the window is `[t0 - r, t0 + r]`, the envelope constants stay at
the **absolute** horizon `T` (tied by `hwin : |t0| + r <= T`) and every *factor* multiplying a
constant is the **elapsed** radius `r`. Landed statements are recovered exactly at
`(t0, r, T) := (0, T, T)`. The landed helpers `uIoc_zero_subset_Icc` and `uIcc_zero_subset_Icc` were
**retired**: they are `Limit.uIoc_subset_window` / `Limit.uIcc_subset_window`
(`Limit/Existence/Class.lean`) at `(t0, r) := (0, T)`, and naming both endpoints removes their
four-way `le_total` case split. `envBound_intervalIntegral` and `envBound_intervalIntegral_sub` are
now stated at a general base point, which *shortens* the first of them (the landed version finished
with a `sub_zero` rewrite that is no longer needed).

The smallness condition `S_in + C_rhs(T)(S).r <= S` is a genuine restriction because `C_rhs` is
**quadratic** in `S` — the pointwise counterpart of `Limit.xlowNorm_regProfileRhs_le`'s quadratic
right-hand side, and the reason a contraction argument here needs a ball rather than a global
Lipschitz bound.

## Downstream users

`Limit/Existence/Local.lean` (iterate membership by induction),
`Limit/Existence/LocalExistence.lean`.

## Compatibility notes

- `envBound_intervalIntegral` is where the `X_low` route would have needed Minkowski's *integral*
  inequality `||int F(s) ds||_{L^2} <= int ||F(s)||_{L^2} ds`. Mathlib has Minkowski only for sums
  of two functions (`ENNReal.lintegral_Lp_add_le`), so that route is blocked;
  `MATH-P20-envelope-not-xlow` records it.

## Deferred tasks

`MATH-P20-envelope-not-xlow`.
