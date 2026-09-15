---
module_path: LandauDamping/Physical/MomentDeriv.lean
import_path: LandauDamping.Physical.MomentDeriv
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - fourier-analysis
  - velocity-moments
  - integration-by-parts
  - uniqueness
  - physical-side
---

# The velocity multiplier at a velocity moment

## Main theorems

- `boxCoeff_congr_ae`, `physCoeff_congr_ae` — `Limit.boxCoeff` is an integral in the position
  variable, so it sees its argument only up to a `boxMeasure`-null set; the second is the fibrewise
  form for the mixed map.
- `physCoeff_fderiv_velocity_ae` — **the landed velocity multiplier with its integrability asked
  only a.e. in position.** `Limit.physCoeff_fderiv_velocity` asks it at *every* position; a
  physical competitor supplies it only almost everywhere (`Limit.ae_integrable_velMonomial_mul_of_memPhysHkEll`
  is a Fubini consequence of a joint `L²` bound), and a fibrewise statement for every `x` would
  need the position sup embedding GATE U4-a declined to add.
- `physCoeff_add` — additivity on jointly integrable profiles, read off the single product integral
  `Limit.physCoeff_eq_prodIntegral`.
- `velMonomial_eq_mul_erase`, `velMonomial_line`, `contDiff_velMonomial`, `differentiable_velMonomial`
  — the monomial with its `j`-th factor split off, its restriction to a coordinate line, and its
  smoothness at every order (hence its differentiability, which the Leibniz step spends).
- `hasDerivAt_velMonomial_line`, `fderiv_velMonomial_single` — **the derivative of the velocity
  monomial**, `∂_{v_j} v^α = α_j v^{α − e_j}`, along the line and as an `fderiv` evaluation. `α − e_j`
  is truncated `ℕ` subtraction and **no case split is needed**: the monomial's own `j`-exponent is
  `α_j − 1` in the same truncated sense, and at `α_j = 0` the coefficient `(α_j : ℂ)` vanishes.
- `fderiv_velMonomial_mul_single` — the Leibniz rule at a velocity moment.
- `physMomentCoeff_fderiv_velocity` — **the headline**, one integration by parts in `v_j`:
  `physMomentCoeff (∂_{v_j}u) α k ξ = i ξ_j · physMomentCoeff u α k ξ − α_j · physMomentCoeff u (α − e_j) k ξ`.

## Mathematical role

This is `Limit.dtMoment`'s pair of summands on the analysis side, and it is the **only** integration
by parts the competitor's equation layer performs: the position one is replaced by
`Limit.physCoeff_shear`, which transports the free-transport profile back to the unsheared
variables and leaves only the velocity multiplier behind.

The sign of the remainder is `−α_j` here and `+α_j` in `Limit.dtMoment` because
`Limit.physCompetitorFamily` carries `(−1)^{|α|}`, which flips between `α` and `α − e_j`. That is
the same convention factor `MATH-R10-competitor-coefficient-convention` pinned, appearing here as
an arithmetic consistency check rather than as a choice.

## Interval and regime

Every `d`, every multi-index `α`, every `j`, `k`, `ξ`. No decay, smallness, Gevrey or
`ε`-uniformity hypothesis. The analytic hypotheses are exactly: velocity integrability of the
moment and of the fibrewise derivative of the moment (a.e. in position), joint integrability of the
two pieces the Leibniz rule separates, and fibrewise differentiability.

## Downstream users

Layer D of `_formalization/r10_physical_uniqueness.blueprint.md` (items 19.26–19.28 and 19.30).

## Compatibility notes

- `ContDiff.differentiable` in this Mathlib takes `n ≠ 0`, not `1 ≤ n`; `one_ne_zero` is what the
  `C^1` extractions pass.
- `fderiv_mul` emits `fderiv ℝ (c * d) v` in the `Pi.mul` spelling, which `rw` will not match
  against a goal written `fun w => c w * d w`. The bridge here is a typed `have`, which crosses the
  gap by defeq; `erw` is the alternative `run_acceleration.md` §4 records.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- `fderiv_velMonomial_single` and its two precursors are generic multivariable calculus and would
  sit equally well in `AnalysisBase` beside `CylinderFourier.velMonomial`. Not filed as a separate
  promotion candidate; it travels with `PROM-R10-phys-hkell`.
