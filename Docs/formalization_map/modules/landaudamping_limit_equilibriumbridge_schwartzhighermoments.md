---
module_path: LandauDamping/Limit/EquilibriumBridge/SchwartzHigherMoments.lean
import_path: LandauDamping.Limit.EquilibriumBridge.SchwartzHigherMoments
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - schwartz
  - velocity-moments
  - naming-identity
---

# The equilibrium's higher velocity moments at a Schwartz-class `f0`

## Main definitions

- `schwartzMomentSupConst` — the sup-bound constant at retained order `N`: the **sum**, over
  `MultiIndex.multiIndexLeDeg d N`, of the `(0,0)` Schwartz seminorm of
  `Fourier(momentSchwartz beta f0)`. A sum rather than a supremum, so that nonemptiness of the
  retained range is never a side condition and nonnegativity is one `Finset.sum_nonneg`.

## Main theorems

- `hasDerivAt_momentFamilyOfProfile_line` — **`hf0line`'s shape at any smooth velocity profile**:
  `d/dr [f0 gamma m (xi + r e_i)]|_{r = tau} = i f0 (gamma + e_i) m (xi + tau e_i)` for
  `f0 = Limit.momentFamilyOfProfile G` with `G` in `C^infty`. The chain rule through the
  re-norming `EuclideanSpace R (Fin d) ~ X d` (definitional on the shared vector space) composed
  with `FieldTrace.iteratedCoordDerivX_add_single`; the `(-i)^{|gamma|}` of the naming convention
  is exactly what turns one coordinate derivative into the factor `i`. Nonzero modes are the
  cutoff's zero on both sides.
- `hasDerivAt_analyticMomentFamilyOfSchwartz_line` — the same at
  `Limit.analyticMomentFamilyOfSchwartz`, whose profile is smooth because the Fourier transform of
  a Schwartz function is Schwartz (`Limit.contDiff_schwartzProfile`).
- `analyticMomentFamilyOfSchwartz_zero_eq_fourier_momentSchwartz` — the zero-mode fibre **is** a
  Schwartz function up to the unit constant `(-i)^{|gamma|}`:
  `EquilibriumBridge/SchwartzMoments.lean`'s `Limit.iteratedCoordDerivE_fourier` read on the chart.
  This is the sentence that makes `hf0bd` free.
- `norm_analyticMomentFamilyOfSchwartz_le_seminorm` — the bound at one multi-index, from Mathlib's
  `SchwartzMap.norm_le_seminorm`.
- `schwartzMomentSupConst_nonneg` — the constant is nonnegative.
- `norm_analyticMomentFamilyOfSchwartz_le` — **`hf0bd`**: one constant bounds every retained
  velocity moment at every velocity frequency, in exactly the shape
  `Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep` consumes.

## Mathematical role

`Limit.EquilibriumClass` controls `f0hat` and its first derivative only — `hf0dec`
(`ass:P10a-analytic`), `hgrad` and `hG0bd` are first order and no further, and `hf0vel` is a
naming identity against a total `coordDerivX` and therefore supplies neither regularity nor a
bound. So the per-moment equation at the epsilon limit carries two hypotheses on the equilibrium's
higher velocity moments, `hf0bd` and `hf0line`; that is register entry
`MATH-R9-equilibrium-higher-moments`.

The entry's own reconsideration (2026-09-06) records that there is nothing left to decide there:
locked semantic decision 10 already commits `f0` to being Schwartz-class, *because* "the
equilibrium is deliberately assumed regular at every moment order, unlike the perturbation". This
module cashes that commitment. Neither statement is new mathematics — `hf0line` is one chain rule
and `hf0bd` is one seminorm — and both were named as the wiring the entry asks for.

The order `N` enters only in the **constant**. Every velocity moment of a Schwartz equilibrium is
individually bounded, at every order; the retained range matters only because a single constant is
required uniformly in `gamma`, and `multiIndexLeDeg d N` is finite.

## Downstream users

`LandauDamping/Limit/EpsilonLimit/HkmClass/MomentEquationSchwartz.lean`, which restates R9 item
(c)'s equation and items (b1)/(b2)'s `Limit.UnregProfileSolutionOn` inhabitation with `hf0bd` and
`hf0line` discharged.

## Compatibility notes

No time variable, no `eps`, no radius, no smallness. Every dimension `d`, every retained order `N`,
every multi-index with `|gamma| <= N`, every lattice mode, every velocity frequency. Global on
`R^d`.

`hasDerivAt_momentFamilyOfProfile_line` is stated at an arbitrary `C^infty` profile rather than at
the Schwartz one, because it uses nothing else — the Schwartz hypothesis is spent only on `hf0bd`.

## Deferred tasks

- No `alignment:` rows: no labelled source statement is formalized here. `cleanLD.tex` `thm:MV`
  states its equilibrium hypothesis as exponential localization and leaves "all velocity moments
  are controlled" implicit in decision 10's Schwartz reading; the labelled rows this module
  supports are the `eq:unreg-profile` rows on
  `landaudamping_limit_epsilonlimit_hkmclass_momentequationschwartz.md`.
- `hasDerivAt_momentFamilyOfProfile_line` mentions `Limit.momentFamilyOfProfile`, a construction of
  this repository, so it is paper-layer by its statement. Its *content* — a line derivative of an
  iterated coordinate derivative on a re-normed carrier — is general; if
  `PROM-R3-equilibrium-bridge-general` is ever acted on, this lemma travels with
  `momentFamilyOfProfile` and not separately.
