---
module_path: LandauDamping/Limit/Existence/Gevrey/Closure.lean
import_path: LandauDamping.Limit.Existence.Gevrey.Closure
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - gevrey
  - envelope
---

# `LandauDamping/Limit/Existence/Gevrey/Closure.lean`

P20b **Layer G3** — the a-posteriori Gevrey upgrade of the constructed limit's velocity moments.
Blueprint items 50 and 51. `Gevrey/Terms.lean` bounds `eq:reg-profile`'s right-hand side at the
Gevrey weight; this module integrates that bound along the Duhamel identity of blueprint item 35
(`Limit.momentOf_picardLimitZero_duhamel`) and reads the result back as a Gevrey envelope of
`Limit.picardLimitZero`'s moments.

## Main definitions

- `gevGradConst` — the Gevrey constant of the equilibrium's velocity gradient at total order `n`
  and radius `lam'`: `(((1/s)/(lam - lam'))^{1/s} . e^{-1/s} + n) . G`. The landed
  `Limit.gevBound_gradVCoeff` produces a component-dependent `(... + alpha_j) . G`; the background
  term needs one constant for all `j`, and `alpha_j <= |alpha|` supplies it.
- `gevRhsConst` — the Gevrey constant of `eq:reg-profile`'s right-hand side at order `alpha`,
  radius `lam'` and absolute horizon `T`. Exactly what `Limit.gevBound_regProfileRhs` produces once
  the graded class's own data are substituted, in the shape the landed polynomial
  `Limit.RegIterHi.envBound_regProfileRhs_momentOf` uses.

## Main theorems

- `gevBound_intervalIntegral` — **item 51**, the Gevrey-weight analogue of the landed
  `Limit.envBound_intervalIntegral`: the weight passes inside a Duhamel integral because it is a
  constant in the integration variable, giving `G . |t - t0|` at a general base point.
- `gevBound_intervalIntegral_sub` — item 51's addendum, the increment form, inheriting the landed
  `Limit.envBound_intervalIntegral_sub`'s asymmetry (`hbound` on `Set.uIoc t' t`, integrability at
  the base point `t0`).
- `gevGradConst_nonneg`, `gevRhsConst_nonneg` — the two constants' positivity lemmas.
- `gevBound_gradVCoeff_total` — the equilibrium's velocity gradient at every radius below `lam1`,
  uniformly in the component, off `Limit.GevData.hf0gev`. `alpha - e_j` stays inside the truncated
  range, which is the only thing the truncation costs here.
- `gevBound_regProfileRhs_momentOf` — the Duhamel integrand's Gevrey envelope at order `alpha`
  along any graded iterate of the setup's own budget; the Gevrey counterpart of the landed
  `Limit.RegIterHi.envBound_regProfileRhs_momentOf`. **The solution's own Gevrey envelope is not an
  input.**
- `gevBound_momentOf_picardLimitZero` — **item 50**, the headline:
  `Gev_{lam'}(a_alpha(t)) <= G_in + |t - t0| . C_gev(T, alpha)` at every window time and every
  truncated multi-index.

## Mathematical role

The upgrade is **affine in the elapsed time**, with no fixed point and no smallness condition, and
that is not an accident of the proof: `Gevrey/Terms.lean`'s three term estimates bound the Gevrey
norm of `eq:reg-profile`'s right-hand side using only Part A's *polynomial* envelope of the
solution (the background term's decay comes from `Pi_eps`'s finite mode support, the quadratic
term's from the regularizer's retained half-Gaussian). So the Duhamel integral of the right-hand
side is bounded with no Gevrey input from the solution, and one integration turns the datum's
envelope into the solution's.

**Role check (blueprint §2 / R-A0).** `gevRhsConst` collects `gevShiftConst d hε s T`,
`shearEnvConst d hε 0 T` and `dtSepsMomentEnv d T ε ...` — every one at the **absolute** horizon
`T`. The factor multiplying it is the **elapsed** `|t - t0|`, delivered by
`gevBound_intervalIntegral` at a general base point. Coarsening to the absolute `|t| <= T` would
still be true and would make a restart at a far base time inherit a constant growing with the
horizon rather than with its own window.

## The radius: a disclosed deviation from blueprint item 50

Blueprint item 50 states its conclusion at the **full** radius `Pp.lam1`. That is unattainable.
`Limit.gradVCoeff f0 alpha j` carries a degree-one factor `eta_j`; the polynomial analogue
`Limit.envBound_gradVCoeff` pays for it with one extra bracket **order**, and a `Limit.GevBound`
has no order to spend — only the radius, via the landed `Limit.gevBound_gradVCoeff`, at cost
`((1/s)/(lam1 - lam'))^{1/s} e^{-1/s}` and requiring `lam' < lam1` strictly. The deviation is
pre-approved and recorded on `DEC-P20b-gevrey-gradient-radius`, now **closed** by item 52.

**The resolution taken: quantify, do not choose.** Items 50 and 51 are landed at *every* `lam'`
with `0 <= lam' < Pp.lam1`, universally quantified in the statement, with the constants named
`def`s of `lam'`. Nothing downstream is committed to a value.

**What Layer G4 instantiates — and the one correction it made.** `GlobalData13.hreg`/`hL2`/`hfinA`
(`Gevrey/GlobalClosure/Data.lean:205-217`) are stated at the time-graded radius `lam P tau`
(`Parameters.lean:236`), never at `P.lam1`. This page and the module docstring originally predicted
that item 52 would instantiate at the **midpoint** `(Pp.lam1 + lam Pp tau)/2`. **It does not, and
the prediction was measured short at the Layer G4 landing.** The landed value is
`Limit.gevUpgradeRadius Pp tau = (3 . Pp.lam1 + lam Pp tau)/4`, because
`GlobalData13`'s weight carries a **Sobolev factor** `<k,eta>^{Pp.sigma+1}` beside its exponential,
and at the midpoint the whole radius surplus is already committed to item 52's stated gap, leaving
nothing to absorb it. At the three-quarter point the surplus is `3/2` times the gap and the spare
half pays for the polynomial.

**What did survive:** item 52's literal stated constant `(Pp.lam1 - lam Pp tau)/2` is unchanged,
and nothing in this module had to be restated — because this module quantifies over the radius
instead of choosing one, the correction was a one-line change in Layer G4 rather than a repair
here. `LandauDamping.lam_lt_lam1` (gated at `0 <= tau`) and `LandauDamping.lam_pos` supply this
module's two radius hypotheses at either value. `Gevrey/Radius.lean` is deliberately not imported
here: the radius is a parameter of these statements, not a commitment of them.

## Why the radius cannot instead vary with time

`gevBound_intervalIntegral` needs one radius `lam` for which `GevBound lam s G (F u)` holds at
*every* `u` of `Set.uIoc t0 t` — the Gevrey weight passes through
`intervalIntegral.norm_integral_le_of_norm_le_const` precisely because it is constant in the
integration variable. `lam Pp .` is strictly decreasing in time, so it cannot be read at the
running variable; a fixed value of it (or of a fixed combination built from it, as
`Limit.gevUpgradeRadius` is) is what the integral tolerates. This is the point (ii)
`DEC-P20b-gevrey-gradient-radius` asked a resolver to check.

## Interval and regime

Every `d`; the graded Picard setup's own window `[t0 - r, t0 + r]` about an arbitrary base time
`t0`; the truncated multi-index range `multiIndexLeDeg d floor(Pp.m)` on which `Limit.GevData`
states the data's envelopes; every radius `0 <= lam' < Pp.lam1`; the Gevrey exponent is `Pp.s`,
which `LDParameters` pins to `(1/3, 1]`.

## Downstream users

`Gevrey/Weighted.lean` (Layer G4, blueprint item 52) and, through it, `Gevrey/Fields.lean`
(blueprint items 53-56).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows are owed.** Blueprint items 50 and 51 both carry `label: —` — they are the
  integrated form of `eq:reg-profile`, whose own rows sit on
  `landaudamping_limit_existence_gevrey_terms.md`, and of `eq:P10-D-duhamel`, whose row sits on
  `landaudamping_limit_existence_momenteqn.md`. Assigning either label again here would duplicate a
  row rather than record a new correspondence. Same situation as `Gevrey/Gain.lean`.
- `gevBound_intervalIntegral_sub` has **no consumer in this packet** (`DEC-P19-ener-modulus`). Its
  consumer is the optional blueprint item 57 (`Limit.enerModulus_picardLimit`), skipped for P20b
  Part B and tracked by that entry. It is landed with
  item 51 because it is the same proof and because leaving the Gevrey half of the landed
  `Limit.envBound_intervalIntegral` / `..._sub` pair missing is what lets the two drift.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

Every Gevrey exponent this module used to state at `P.sstar` is now `P.s`, the exponent
`cleanLD.tex` `thm:MV` measures the datum at and states scattering at. The change is a **retype,
not a re-derivation**: the proofs here spend only `0 < exponent` (`LandauDamping.s_pos`) and
`exponent <= 1` (`LandauDamping.s_le_one`), both of which `P.s` satisfies, and no step compares the
two exponents. The equilibrium's own envelope stays at `P.sstar` -- that exponent is the source's
(`ass:P07-f0`) -- and enters the `P.s`-typed chain through `Limit.GevBound.mono_exponent_down`,
which lowers a Gevrey exponent at the same radius and the same constant because `1 <= <k,eta>`.

No statement weakened: at a fixed radius the `P.s` weight is pointwise SMALLER than the `P.sstar`
one, so a `P.s` envelope on a datum is a weaker hypothesis and a `P.s` bound on a constructed
object is a weaker conclusion -- but the datum-side hypotheses and the carrier-side conclusions
move together, and the headline that consumes them is stated at the source's exponent throughout.
