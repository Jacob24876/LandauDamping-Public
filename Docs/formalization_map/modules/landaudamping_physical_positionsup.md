---
module_path: LandauDamping/Physical/PositionSup.lean
import_path: LandauDamping.Physical.PositionSup
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - harmonic-analysis
  - fourier
  - sobolev-embedding
  - uniqueness
  - physical-side
---

# The position sup bound

## Main definitions

- `positionSupConst`, `positionSupConst_nonneg` — the constant of the sup bound (the mode
  normalization, the bracket constant of the coefficient bound, and the lattice `p`-series
  `∑_k ⟨k⟩^{-2N}`) and its positivity lemma, stated separately as `AGENTS.md` asks of every named
  constant.

## Main theorems

- `contDiffOrder_le`, `contDiffOrder_ne_zero` — the only two smoothness-order casts the file uses,
  both private: monotonicity along `ℕ → WithTop ℕ∞`, and "a positive order is nonzero", which is
  the shape `ContDiff.differentiable` asks for.
- `contDiff_coordDerivX_natOrder`, `contDiff_iterate_coordDerivX_natOrder`, `periodicX2pi_iterate_coordDerivX` — one
  coordinate derivative costs one order of smoothness, the `m`-fold one costs `m`, and periodicity
  survives every step.
- `boxCoeff_iterate_coordDerivX` — **the position multiplier, iterated**:
  `boxCoeff (∂_{x_j}^m w) k = (i k_j)^m · boxCoeff w k`. Each step is `Limit.boxCoeff_coordDerivX`,
  whose hypotheses are continuity, periodicity, differentiability and continuity of the derivative
  — **no dominating function appears**, which is exactly why the position-only argument is cheaper
  than the mixed one.
- `latticeBracket_pow_le_sum_coord_pow`, `latticeBracket_pow_mul_norm_boxCoeff_le` — the bracket
  bounded by pure coordinate powers (`Limit.mixedBracket_pow_le_sum_coord_pow` at velocity
  frequency `0`), and the resulting weighted coefficient bound
  `⟨k⟩^{2N}‖boxCoeff w k‖ ≤ (1+2d)^N·boxCoeffConst d·(∫‖w‖ + ∑_j∫‖∂_{x_j}^{2N}w‖)`.
- `summable_latticeBracket_npow_inv` — the lattice `p`-series in the `npow` spelling the
  coefficient bound produces.
- `norm_le_positionSupConst_mul` — **the headline**:
  `‖w x‖ ≤ C_{d,N}·(∫_{Q_d}‖w‖ + ∑_j∫_{Q_d}‖∂_{x_j}^{2N}w‖)`, uniformly in `x`, for `2π`-periodic
  `w` of class `C^{2N+1}` with `d < 2N`.
- `norm_le_positionSupConst_mul_fibre` — the same read fibrewise in the velocity, which is the
  shape `Limit.PositionMultiplierHyp`'s two dominating functions are built from.
  `Limit.iteratedPositionDeriv` is *definitionally* the fibrewise iterate, so this costs nothing.

## Mathematical role

Every uniform-in-position hypothesis of the physical uniqueness argument asks for the same object:
an `x`-uniform bound on a periodic function by `L¹` norms of its pure position derivatives.
Amendment A5 of `_formalization/r10_physical_uniqueness.blueprint.md` recorded that neither
repository had such a bound and weakened blueprint item 19.12 to a joint-integrability statement
accordingly. This module supplies it.

**It costs no new analysis.** It is `Limit.Envelope`'s argument run in the position variable alone,
where the multiplier `Limit.boxCoeff_coordDerivX` needs no dominating function at all: continuity,
periodicity and differentiability are free for a `C^{2N+1}` periodic function. The chain is the
iterated multiplier, then the bracket inequality, then the lattice `p`-series (which makes the
Fourier series absolutely convergent), then `Limit.hasSum_boxCoeff_fourierMode`, which returns `w`
itself. The modulus of a sum is at most the sum of the moduli, and that is the bound.

## Interval and regime

Every dimension `d`, every `N` with `1 ≤ N` and `d < 2N`, every `2π`-periodic `w` of class
`C^{2N+1}` on the cover. The `1 ≤ N` is not cosmetic: at `N = 0` the velocity-coordinate sum
`∑_i 0^{2N}` in the bracket inequality is `d`, not `0`, and the coefficient bound's grouping step
fails. No decay, smallness or Gevrey hypothesis appears; the box has finite measure, so nothing
about integrability on it is assumed either.

## Downstream users

The domination hypotheses of the physical uniqueness argument: `Limit.PositionMultiplierHyp`'s two
dominating functions, and blueprint item 19.12's `x`-uniform half.

## Compatibility notes

- The smoothness order lives in `WithTop ℕ∞`, where `ℕ`-casts do not simplify on their own, which
  is why the two private order lemmas listed above exist and why every `of_le`/`differentiable`
  call goes through them rather than through `exact_mod_cast` inline.
- `Real.rpow_natCast` matches `x ^ (↑n : ℝ)` with a *single* cast, so `2 * (N : ℝ)` has to be
  rewritten to `((2 * N : ℕ) : ℝ)` first. Both `rpow`/`npow` conversions in this file do that.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- **Promotion.** This is generic harmonic analysis on the `2π`-cover of `𝕋^d`. It is stated through
  `Limit.boxCoeff` and `PeriodicSynthesis.fourierMode`, which carry this repository's own
  normalization, so it travels with `PROM-R10-phys-hkell` rather than being filed as a separate
  candidate.
