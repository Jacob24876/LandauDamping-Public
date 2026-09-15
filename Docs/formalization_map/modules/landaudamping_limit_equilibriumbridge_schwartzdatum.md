---
module_path: LandauDamping/Limit/EquilibriumBridge/SchwartzDatum.lean
import_path: LandauDamping.Limit.EquilibriumBridge.SchwartzDatum
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: equilibriumClass_of_schwartz
    status: partial
    divergence: "Retypes `Limit.equilibriumClass_of_analyticMomentDatum` over `thm:MV`'s own
      quantifier -- a Schwartz-class physical `f0 : Schwartz(R^d_v, C)` -- with the coefficient family
      CONSTRUCTED from it by mixed Fourier transform (`Limit.analyticMomentFamilyOfSchwartz`) and
      the naming equation PROVED (`Limit.isVelocityMomentFamily_schwartz`) rather than carried.
      Two respects in which it is still narrower than the display. (i) RADIUS MARGIN: the
      equilibrium class is delivered at a radius `lam` STRICTLY below the radius `lam0` at which
      cleanLD's displayed `L2` bound is assumed, because `hreg`'s `L1` leg does not follow from
      that bound at `lam0` itself -- see the counterexample on
      `landaudamping_limit_equilibriumbridge_momentprofile.md` and register entry
      `MATH-R3-hreg-radius-margin`. cleanLD's own `lam0 > lam1 > lam2 > 0` supplies the margin, so
      no downstream hypothesis is strengthened: `hlam1 : P.lam1 < lam` is still cleanLD's ordering,
      one rung further in. (ii) `(2pi)^{|alpha|}`: the hypothesis is cleanLD's displayed sum read
      through Mathlib's normalization, under which the family is
      `(-2pi)^{|alpha|} Fourier(v^alpha f0)`, so `physicalMomentSum` exceeds cleanLD's own sum by
      at most `(2pi)^{M_0}`, absorbed into `delta0` whose dependency list already contains `M_0`.
      That identity is no longer an assertion: it is proved as
      `Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment`
      (`EquilibriumBridge/SchwartzMoments.lean`). Everything else matches `thm:MV`: `d < 2q` at
      moments of order `<= q+1` IS `M_0 > d/2 + 1`, and `bridgeDelta0`'s dependency list is a
      sub-list of cleanLD's."
tags:
  - equilibrium
  - main-theorem
  - schwartz
  - velocity-moments
---

# `thm:MV`'s equilibrium hypothesis over a Schwartz-class physical `f0`

## Main definitions

- `schwartzProfile f0` — `Fourier f0` pulled back to the sup-normed carrier `X d` on which this
  repository's coordinate derivatives live.
- `analyticMomentFamilyOfSchwartz f0` — **the velocity-moment family built from a Schwartz physical
  equilibrium**: `momentFamilyOfProfile (schwartzProfile f0)`, i.e.
  `1_{k=0} (-i)^{|alpha|} d_eta^alpha (Fourier f0)`.

## Main theorems

- `contDiff_schwartzProfile` — the Fourier transform of a Schwartz function is Schwartz, hence
  `C^infty`. **The single place the Schwartz hypothesis is spent.**
- `isVelocityMomentFamily_schwartz` — **`ass:P07-f0`'s naming equation, proved rather than
  assumed**, for the constructed family. This is the sentence
  `MATH-MAIN-equilibrium-public-bridge`'s trigger asks for.
- `analyticMomentFamilyOfSchwartz_zero_zero` — the zeroth moment at the zero mode **is**
  `Fourier f0`; the family is not a re-indexing of some other function.
- `analyticMomentDatum_of_schwartz` — all four fields of `Limit.AnalyticMomentDatum` at a
  Schwartz-class `f0`, from cleanLD's displayed `L2` finiteness at `lam0 > lam`.
- `physicalMomentSum_mono_lam` — cleanLD's displayed moment sum is monotone in the radius, **given**
  integrability at the larger radius. Without that hypothesis the `sqrt(int .)` spelling would
  compare junk values, the trap `AnalyticMomentDatum.hL2` records.
- `equilibriumClass_of_schwartz` — **the deliverable**: `thm:MV`'s equilibrium conclusion, over a
  Schwartz-class physical `f0`, with the moment bound imposed at the delivered radius `lam`.
- `contDiff_analyticMomentFamilyOfSchwartz` — every fibre of the constructed family is `C^inf` on the chart, a constant times a coordinate derivative of the smooth Schwartz profile.
- `measurable_analyticMomentFamilyOfSchwartz` — and hence measurable on the velocity frequency; this is the `hf0meas` input the field-damping constructors ask of the equilibrium, obtained from `f0` alone rather than from the datum's `Limit.MomentData`.
- `equilibriumClass_of_schwartz_of_bound_at_lam0` — the same with the moment bound imposed at
  cleanLD's own `lam0`, exactly where `thm:MV` writes it.

## Mathematical role

`Limit.equilibriumClass_of_analyticMomentDatum` quantifies over a *coefficient family* carrying its
naming equation, not over a physical equilibrium; that gap was the whole residual of register entry
`MATH-MAIN-equilibrium-public-bridge`. Closing it is what the human author's locked semantic
decision 10 — `f0` is Schwartz-class, not merely `C^infty`
(`_formalization/main_theorem_repairs_handoff.md`, 2026-09-04) — unblocks.

### Where the Schwartz hypothesis is spent, and where it is not

Exactly one place: `hreg`'s `C^infty` conjunct. `AnalyticMomentDatum.hvel` and
`.continuousMoment` are quantified over **unbounded** multi-index order — that is
`EquilibriumClass.hf0vel`'s own pre-existing convention, `ass:P07-f0` — so arbitrarily many
`eta`-derivatives of `f0hat` must exist and be continuous, which a merely-`C^infty`, non-decaying
`f0` does not supply (such an `f0` need not even be integrable, so `Fourier f0` need not be
defined). This is **not** Paley-Wiener; it is the ordinary fact that the Fourier transform
preserves the Schwartz class. Nothing else uses it: the naming equation is pure calculus and the
two `L2` fields are cleanLD's own displayed hypothesis.

### The radius margin

Delivered at any `0 < lam < lam0`. The margin is spent once, in `hreg`'s `L1` leg, and it is
necessary — see `landaudamping_limit_equilibriumbridge_momentprofile.md` for the counterexample and
`MATH-R3-hreg-radius-margin` for the register entry. cleanLD's `lam0 > lam1 > lam2 > 0` supplies
it.

## Downstream users

- `LandauDamping/Limit/EquilibriumBridge/SchwartzMoments.lean` — proves the `(2pi)^{|alpha|}`
  reconciliation for `analyticMomentFamilyOfSchwartz`.
- The public main theorem, once R1 routes cleanLD's `f0` hypothesis through this constructor
  instead of through an `AnalyticMomentDatum` binder.

## Compatibility notes

No time variable, no `eps`. Every dimension `d`, every `q` with `d < 2q`, every pair
`0 < lam < lam0`, every mode. The delivered `EquilibriumClass.lam0` field is `lam`, not `lam0`.

## Deferred tasks

- The radius margin (i) of the alignment row is `MATH-R3-hreg-radius-margin`, status `standing`.
- `cleanLD.tex`'s displayed `f0` hypothesis still reads "smooth function"; per locked semantic
  decision 10 it should read "Schwartz-class". Flagged to the author rather than edited here, since
  it is the paper source. Recorded on `MATH-R3-hreg-radius-margin`'s `why:`.
