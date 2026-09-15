---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/GevreyDomination.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.GevreyDomination
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - gevrey
  - epsilon-limit
  - integrability
  - uniqueness
---

# Stage 0 of R9 item (b3): the horizon-uniform Gevrey pair, and the Gevrey majorant's threshold-free integrability

## Main definitions

- `gevreyMajorant` — the profile `⟨k,η⟩^ρ·e^{−λ⟨k,η⟩^s}` as a function of the coefficient index.

## Main theorems

- `EpsilonLimitSetup.norm_limitMomentRep_gevrey_le_horizon` — **check 1**: the decay of every retained limiting moment at a single horizon-wide pair `(C, λ) = (gevreyMomentSupConst d P q 0 M, λ†(T))`.
- `EpsilonLimitSetup.hasMixedGevreyDecay_limitMomentRep_horizon` — the same, as membership in `Limit.HasMixedGevreyDecay`.
- `gevreyMajorant_nonneg`, `measurable_gevreyMajorant` — the majorant's two housekeeping facts.
- `gevreyMajorant_le` — the Gevrey split: half the exponential pays for the whole polynomial weight and leaves `⟨η⟩^{−(d+1)}·e^{−(λ/2)⟨k⟩^s}`.
- `integrable_latticeTail_mul_jbr_rpow_coeffMeasure` — a summable lattice tail times an integrable velocity fibre is integrable on `count ⊗ volume`.
- `integrable_gevreyMajorant_coeffMeasure` — **check 2**: the Gevrey majorant is integrable on `count ⊗ volume` at **every** `ρ ≥ 0`, with no relation between `ρ` and `d`.
- `integrable_of_le_gevreyMajorant` — the usable domination form.

## Mathematical role

This module discharges the two verification checks
`_formalization/r9_pairlevel_licenses.blueprint.md` Stage 0 requires *before* any pair-level
licence is attempted, because `_formalization/r9_pairlevel_licenses_scoping.md` flags them as the
two places a surprise could hide. **Both pass, and both are settled by a theorem rather than by an
appeal to plausibility.**

**Check 1 — is the `ε`-limit Gevrey amplitude uniform in `t` on the horizon?** Yes, and at both
ends of the bound. The amplitude half was **already landed** and needed nothing new:
`Limit.gevreySupConst_le_zero` (`EpsilonLimit/JointRegularity/Uniform.lean`) at the zeroth moment
and `Limit.gevreyMomentSupConst_le_zero` (`HkmClass/LimitEquation.lean`) at every retained one,
both because the amplitude is nondecreasing in the Gevrey radius (`Limit.Csup_mono_mu`) and the
radius is antitone (`Limit.lam_le_lam_of_le`), so `λ†(t) ≤ λ†(0)`. What was missing is the form
that keeps the **exponential**, which is what a majorant argument needs: the *rate* moves the other
way, `λ†(T) ≤ λ†(t)` for `t ≤ T`, and replacing `λ†(t)` by `λ†(T)` only weakens the exponential.
This module supplies that at every retained moment. Nothing grows with `t`.

**Check 2 — does residual (b)'s `q₀ > d` threshold survive a Gevrey weight?** **No: the threshold
is an artefact of the polynomial majorant and disappears entirely.** The comparison is exact and is
worth stating as such, because `MATH-P15a-uniqueness-assembly` records the threshold as *"not
negotiable"*:

* `Limit.integrable_mixedBracket_rpow_neg_coeffMeasure` (`Barrier/EnergyDeriv.lean`) integrates
  `⟨k,η⟩^{−2q₀}` against `count ⊗ volume` and is **false at `q₀ ≤ d`** — that is the threshold
  `Limit.integrable_energyDomFun` inherits;
* `integrable_gevreyMajorant_coeffMeasure` here integrates `⟨k,η⟩^{ρ}·e^{−λ⟨k,η⟩^{s}}` against the
  same measure at **every** `ρ ≥ 0`.

The proof is the one-line Gevrey split, done once: halve the exponential, spend the first half on
the whole polynomial weight *plus* the two convergence factors
(`Limit.exp_neg_mul_rpow_le_rpow_neg` at the order `ρ + d + 1`), and keep the second half for the
lattice sum. What is left is `⟨η⟩^{−(d+1)}` in the fibre (`Limit.integrable_jbr_rpow_neg`,
threshold `d < d+1`, always true) times `e^{−(λ/2)⟨k⟩^{s}}` on the lattice
(`Limit.summable_exp_neg_mul_latticeBracket_rpow`).

## Compatibility notes

⚠ **What check 2 does and does not license.** It says the frequency-space integrability half of
residual (b) is free *once both slots of the energy derivative carry a Gevrey majorant*. It says
nothing about a slot carrying only a `Limit.EnvBound` at a finite order — there the threshold is
real, and the margin has to come from the class's own spare orders (`Limit.pmidOf q0 d`) instead.
That distinction is what `HkmClass/PairLicense.lean` then measures, and it is why residual (b) does
**not** close: the uniqueness statement compares two members of `Limit.HkmSolution`, only one of
which can be the `ε` limit, so the difference of the two carries no Gevrey bound at all.

## Interval and regime

Check 1: every `t ∈ [0,T]`, every retained `β` with `|β| + q ≤ ⌊P.m⌋` and `d < 2q`; the amplitude
is read at `t = 0` and the rate at `t = T`. Check 2: every Gevrey rate `λ > 0`, every Gevrey
exponent `s > 0`, every polynomial order `ρ ≥ 0`, every dimension `d` — no threshold anywhere.

## Downstream users

None yet in Lean. Check 1's horizon-uniform decay instance is the shape every uniform-in-`t`
argument at a retained moment will consume (the `β = 0` case,
`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon`, already has several). Check 2 is the
majorant a future construction of residual (b)'s dominating function would run against, in the
regime where both slots are Gevrey-controlled.

## Deferred tasks

None of its own. The residuals it measures are recorded on `MATH-P15a-uniqueness-assembly`.
