---
module_path: LandauDamping/Limit/Scattering.lean
import_path: LandauDamping.Limit.Scattering
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: prop:P15-scattering
    declaration: field_le_streamNorm
    status: partial
    divergence: "the density-tracking display of the proposition's proof: `lem:P15-field` Steps
      1-3 rerun **without** absorbing the density factor into the joint Sobolev norm, so that the
      bound is by `||A(tau) rho-hat(tau)||_{l^2_k}` and not by the energy. Stated against the
      `ScatteringData` bundle rather than under `thm:P15-limit`'s hypotheses (gate G-2 branch
      (b)), and the constant carries this repository's `fourierMode` normalization
      `(2 pi)^{-d/2}`."
  - label: prop:P15-scattering
    declaration: scattering_tail_integrable
    status: partial
    divergence: "the Cauchy-Schwarz weight of the proposition's proof, in the corrected form.
      **This is the source's own correction C4**: its transcription bounds an `L^1_tau(0,infty)`
      quantity by an `L^2_tau` one with **no weight**, which is false; the weight `<tau>^{-b}` is
      what repairs it, and it is integrable exactly because `b > 6`."
  - label: prop:P15-scattering
    declaration: field_L1_tail_le
    status: partial
    divergence: "the `L^1_tau` field bound on tails, stated in `ℝ≥0∞` (which is where
      `phaseSupSobolevNorm` lives, so no `MemLp` side conditions are needed) and against the
      `ScatteringData` bundle."
  - label: prop:P15-scattering
    declaration: scattering_cauchy
    status: partial
    divergence: "the Cauchy clause, stated against the `ScatteringData` bundle; it consumes the
      bundle's flag-F5 Duhamel increment field rather than a proved identity (register entry
      `MATH-P15-duhamel-F5`)."
  - label: prop:P15-scattering
    declaration: scattering
    status: partial
    divergence: "the constant is existentially bound and depends on the fixed data, `K_E` and
      `eps_0`, rather than being the displayed `C_scat*K_rho*K_E*eps_0^2`: **finding M4** -- the
      source's display carries a factor `K_rho*eps_0` that its own proof does not produce. The
      qualitative conclusion, convergence to `f_infty` in `X_scat`, is unaffected. Also stated
      against the `ScatteringData` bundle, and the scattering state is a coeFn representative of an
      `Lp` limit rather than a distinguished function, since `X_scat` is a seminorm on bare
      coefficient fields. **Edited 2026-09-04 (R6), additively**: the statement gained two further
      conjuncts, `MemLp (finf alpha) 2 (coeffMeasure d d)` for every `alpha`, and the same
      convergence read in `ENNReal` as `eLpNorm (f(t,alpha) - finf alpha) 2 -> 0` for `alpha` in
      `multiIndexLeDeg d Nscat`. Neither is recoverable from the original conclusion -- a real
      bound on the `toReal`-valued `sobolevNormQ` carries no finiteness -- and
      `WeightedScattering/Inherit.lean` needs the `ENNReal` form to reach `TendstoInMeasure`."
  - label: eq:P15-scattering-concl
    declaration: scattering
    status: partial
    divergence: "same declaration; the displayed conclusion, with the existentially bound constant
      of finding M4 in place of `C_scat*K_rho*K_E*eps_0^2`."
tags:
  - landau-damping
  - p15
  - scattering
---

# `LandauDamping/Limit/Scattering.lean`

Layer F: the profile scatters in `X_scat`, stated against the `ScatteringData` bundle.

## Main definitions

- `scatTail`, `scatTailE` — the density tail `∫_t^∞ ⟨τ⟩^{2b}‖Aρ̂(τ)‖² dτ`, real and `ℝ≥0∞`.
- `scatWeightTail` — the tail integral of the Cauchy–Schwarz weight.
- `scatWeight` — the Cauchy–Schwarz weight `(1+τ)⟨τ⟩^{-b}`.

## Main theorems

- `field_le_streamNorm` — the density-tracking field bound: all the decay comes from `Aρ̂`,
  because `𝓔_τ(f(τ))` is only bounded.
- `scattering_tail_integrable` — correction C4's weight.
- `scatTail_nonneg`, `scatTail_le`, `scatTail_eq_toReal` — the tail's real-valued API.
- `scatTailE`, `scatTailE_le`, `scatTailE_ne_top` — its junk-free `ℝ≥0∞` form and finiteness,
  which is what the bundle's `rhoTail` field actually bounds.
- `scatWeightTail`, `scatWeightTail_ne_top`, `scatWeightTail_mono`, `scatWeight_sq_of_nonneg` —
  the Cauchy–Schwarz weight's tail integral and its monotonicity.
- `exists_setLIntegral_Ioi_lt`, `integral_toReal_le_toReal_setLIntegral` — the two measure-theoretic
  steps that make the tail vanish and let the `ℝ≥0∞` bound be read in `ℝ`.
- `envelope_L1_tail_le` — the Cauchy–Schwarz step on the **mode-sum envelope**, with a uniform
  ceiling `E` on the decay factor frozen out first; the form the re-contracted Duhamel field feeds.
- `integral_envelope_le` — the envelope's Bochner integral, bounded by its own lower integral.
- `scatIncrement_le` — the `X_scat` increment bound, Duhamel composed with `envelope_L1_tail_le`.
- `field_L1_tail_le` — the `L¹_τ` field bound on tails, on the sup-norm field.
- `sobolevWeight_zero_eq_one`, `sobolevNormQ_congr_ae`, `weightedCoeffSq_zero_eq_eLpNorm_sq`, `sobolevNormQ_zero_eq_eLpNorm`, `memLp_two_of_scatteringData` — the `L²` reading of `X_scat`: at Sobolev order `0` the
  weight is `1`, so each `xscatNorm` summand **is** an `L²(coeffMeasure d d)` norm and the
  family factors through `Lp ℂ 2 (coeffMeasure d d)`, which is complete.
- `scattering_cauchy` — `prop:P15-scattering`'s Cauchy clause.
- `scattering` — `prop:P15-scattering`, `eq:P15-scattering-concl`.

## Mathematical role

`𝓔_τ(f(τ))` does **not** decay, so no energy bookkeeping produces a Cauchy property in time. The
decay comes from the density: `Rho_ε(∞) ≤ 2K_ρε₀` is a *weighted `L²_τ`* bound, and
`field_le_streamNorm` converts it into a bound on the field. Cauchy–Schwarz against the integrable
weight `⟨τ⟩^{-b}` makes the field `L¹_τ` on tails with a vanishing tail, and the Duhamel increment
turns that into the Cauchy property.

## Downstream users

`LandauDamping/Limit/Damping.lean`.

## Compatibility notes

`streamDensityNorm` and `scatTail` sum over the punctured lattice, matching `Rho_eps`.

⚠ **`scatFieldConst`, `half_dim_lt_sigma_sub_one`, `scatFieldConst_pos` and `scatFieldConst_nonneg`
moved to `Limit/ScatteringData.lean` on 2026-09-06**, unchanged and under the same names, because
`ScatteringData.duhamelIncrement`'s re-contracted right-hand side (`streamFieldEnvelope`) states
its bound at that constant. Every use in this file and in `Limit/WeightedScattering/` resolves
through the import and is unaffected.

⚠ **`scatIncrement_le` no longer runs through `field_L1_tail_le`.** Since the same-day
re-contraction of `ScatteringData.duhamelIncrement` the bundle field already speaks the mode-sum
language, so the pointwise field bound `field_le_streamNorm` is consumed *inside*
`streamFieldEnvelope` and the Cauchy–Schwarz step is `envelope_L1_tail_le`. The conclusion of
`scatIncrement_le` is unchanged, at the same constant; `field_le_streamNorm` and
`field_L1_tail_le` are untouched and keep their `alignment:` rows, since they are statements about
the field in the source's own norm and have their own consumers.

**The two `Lp` clauses added to `scattering` on 2026-09-04 (R6).** The edit was **additive**: the
two new conjuncts — `MemLp (finf α) 2 (coeffMeasure d d)` for every `α`, and the convergence read
in `ℝ≥0∞` as `eLpNorm (f(t,α) − f_∞ α) 2 → 0` for `α ∈ multiIndexLeDeg d Nscat` — were appended to
the existing conclusion, which is unchanged. Both are free inside the proof (`f_∞ α` *is* a `coeFn`
of an `Lp` element and the Cauchy argument *is* convergence in `Lp`), and neither was recoverable
from the original conclusion. The only consumers of `Limit.scattering` in the tree were the
`Book.MainResults.main_scattering` alias, which inherits the strengthening, and the `#print axioms`
line of `Meta/AxiomsAudit/Limit.lean`; no consumer was broken, and the public result is strictly
stronger. The new clauses are what `Limit/WeightedScattering/Inherit.lean` and `Assembly.lean`
consume.

## Deferred tasks

See the `alignment:` rows and the module docstring.

`HYG-scattering-soft-cap` — this module crossed `check_file_sizes.py`'s **soft** cap (800 lines)
on 2026-09-06, going from 760 to 886 when `envelope_L1_tail_le` and `integral_envelope_le` were
added for the re-contracted Duhamel field. It is a warning, not a gate failure (the hard cap is
1500), and nineteen other files already sit above the soft cap. Recorded rather than absorbed, on
`HYG-all-lean-hard-cap`'s precedent that each pass names its own contribution. The split this
wants is a `Limit/ScatteringTails.lean` holding `scatWeight`, `scatTail`, `scatTailE`,
`scatWeightTail` and their lemmas together with the two new envelope lemmas — the seam is real,
but it moves labeled, landed declarations between pages, which is not work to do in the same pass
as a statement change.
