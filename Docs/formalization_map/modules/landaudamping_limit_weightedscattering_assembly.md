---
module_path: LandauDamping/Limit/WeightedScattering/Assembly.lean
import_path: LandauDamping.Limit.WeightedScattering.Assembly
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: weighted_scattering
    status: partial
    divergence: "the scattering clause at a `ScatteringData` bundle: convergence in the source's
      Gevrey-weighted norm is unconditional, but the source's RATE is delivered only under the
      added hypothesis `hdecay` on the unweighted difference (register entry
      `MATH-R6-unweighted-decay`). The cutoff is the bundle's `N_scat` rather than the source's
      `m-1`, and the constant is existentially bound."
tags:
  - scattering
  - gevrey
  - weighted-norm
  - radius-gap
  - landau-damping
  - r6
---

# R6 — the weighted scattering statement at a `ScatteringData` bundle

Composes the four stages into one theorem: the landed `Limit.scattering` (with the two `Lp` clauses
R6 added to it), the inheritance of the uniform Gevrey bound, the radius-gap split at the bundle,
and the split spent against `⟨t⟩^s`.

## Main theorems

- `gevreyNormBAt_lamInf_le_of_scattering` — the scattering profile inherits the uniform Gevrey bound at the fixed radius `λ_∞`: `Inherit.lean`'s lower semicontinuity run along the integer times `t = n`, returning both the `ℝ≥0∞` finiteness every downstream split needs and the real bound itself.
- `weighted_scattering` — **R6 at a `ScatteringData` bundle**: there is a profile `f_∞` with every moment in `L²`, inheriting `eq:P15-limit-bounds`' Gevrey bound at `λ_∞`, with `f(t) → f_∞` in the Gevrey-weighted norm `xscatGevNorm λ₂ s` unconditionally, and with the source's printed display (exact exponent `(λ₁−λ₂)/10`) under the added hypothesis `hdecay` on the unweighted difference.

## Mathematical role

The **topology upgrade is unconditional**: `weighted_scattering` proves convergence in
`cleanLD.tex`'s Gevrey-weighted norm from the `ScatteringData` bundle alone, a strict strengthening
of `Limit.scattering`, whose conclusion is in the unweighted `X_scat`.

The **printed rate is conditional**, and its one missing input is isolated in the final clause as
the explicit hypothesis `hdecay`. `Rate.lean` explains why no choice of split radius can
manufacture that decay (`⟨t⟩` does not occur in the mixed bracket `⟨k,η⟩`). **R6 is therefore not
closed by this module**; what is closed is everything except that one input, with the radius
arithmetic exact.

Faithfulness, stated plainly: the third clause is **weaker** than the source's display, which
asserts the rate unconditionally; the fourth clause is the source's display verbatim in its
exponent, under `hdecay`. Both departures are disclosed here and in the `alignment:` row.

## Downstream users

None yet inside the tree — this is the packet's public statement. It is the intended input to the
main-theorem scattering clause of `_formalization/main_theorem_repairs_handoff.md` §R6.

## Compatibility notes

Every `t ≥ 0`, at any `ScatteringData` bundle. Cutoff `N_scat` under the bundle's standing
`hNscat : N_scat + 1 ≤ ⌊m⌋`; radius hierarchy `0 < λ₂ < λ_∞ < λ₁` from `ass:P01-params`, and
nothing more. The two `Lp` clauses this module consumes from `Limit.scattering` were added
additively by R6; see that page's `## Compatibility notes`.

## Deferred tasks

- `MATH-R6-unweighted-decay` — the decay of the unweighted `X_scat` difference was this module's
  one open input; **discharged 2026-09-05** in
  `landaudamping_limit_weightedscattering_puncturedfield.md` /
  `..._decay.md`, and assembled in `..._close.md` as
  `Limit.weighted_scattering_stretched` (unconditional, exponent `λ_∞ − λ₂`) and
  `Limit.weighted_scattering_rate` (the source's printed `(λ₁−λ₂)/10`, under the radius budget
  `λ₁ + 9λ₂ ≤ 10λ_∞`). This module's statement is unchanged and keeps `hdecay` explicit; the
  register entry is narrowed to the radius budget.
- `MATH-MAIN-quantitative-endpoints` — the packet-level endpoint for the quantitative scattering
  display in the public main theorem.
