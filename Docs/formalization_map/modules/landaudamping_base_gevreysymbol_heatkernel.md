---
module_path: LandauDamping/Base/GevreySymbol/HeatKernel.lean
import_path: LandauDamping.Base.GevreySymbol.HeatKernel
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: def:P11-H
    declaration: thetaepsHeat
    status: proved
  - label: def:P11-H
    declaration: integral_thetaepsHeat
    status: proved
  - label: def:P11-H
    declaration: thetaepsHeat_eq_bare_transform_smul
    status: partial
    divergence: the bridge to the unnormalized transform is stated with `thetaepsFourier`'s body
      written out rather than with the name, because the P11 repair makes
      `Base/FieldTrace/Defs.lean` import this file and so this file must not import `Defs.lean`;
      the two right-hand sides are `thetaepsFourier_def` apart, and the named bridge belongs in
      `Defs.lean` beside `thetaepsFourier`.
  - label: eq:P11-field-flat
    declaration: sqrt_integral_thetaepsHeat_sq
    status: partial
    divergence: the Cauchy-Schwarz factor `norm of Theta_eps in L2 = (8 pi eps^2)^{-n/4}` only,
      not the mode-wise field bound `lem:P11-field-bound-flat` it feeds, which is item 25 of the
      P11 repair slice and is not landed here.
tags:
  - landau-damping
  - p11
  - gaussian
  - heat-kernel
  - normalization
  - promotion-candidate
---

# The normalized velocity heat kernel `Θ_ε` (P11 item 5)

## Main definitions
- `thetaepsHeat` — **`def:P11-H`**, the unit-mass Gaussian
  `Θ_ε(w) = (4πε²)^{-n/2} e^{-‖w‖²/(4ε²)}` on `EuclideanSpace ℝ (Fin n)`; the `Θ_ε` of
  `eq:P11-Jsymbol`, and the kernel every P11 statement smears against.

## Main theorems
- `rpow_mul_rpow_eq_rpow_of_log`, `rpow_eq_rpow_of_log` — the `rpow` bookkeeping device: an
  identity between products of real powers of positive bases is a *linear* identity in the
  logarithms, which `ring` closes. Exists because the exponents here (`-n/2`, `n/2`, `-n/4`) are
  real, so `Real.rpow_natCast` does not apply.
- `log_gauss_bases` — the five logarithm decompositions (`4πε²`, `2πε²`, `8πε²`, `π/ε²`, `2π`) in
  terms of `log 2`, `log π`, `log ε`.
- `thetaepsHeat_def`, `thetaepsHeat_pos`, `thetaepsHeat_nonneg` — the unfolding and positivity
  lemmas; positivity needs `0 < ε`.
- `thetaepsHeat_neg` — `Θ_ε` is even, depending on `w` only through `‖w‖`; what keeps the repaired
  regularizer conjugation-symmetric (`lem:P11-repair-inert`).
- `thetaepsHeat_eq_bare_transform_smul` — the `(2π)^n` arithmetic:
  `Θ_ε = (2π)^{-n}·((π/ε²)^{n/2} e^{-‖w‖²/(4ε²)})`, whose right factor is
  `FieldTrace.thetaepsFourier`. Hence `∫ϑ̂_ε = (2π)^n`.
- `integral_thetaepsHeat` — **`∫ Θ_ε = 1`** for every `ε > 0`, from Mathlib's finite-dimensional
  Gaussian value at rate `1/(4ε²)`.
- `integrable_thetaepsHeat` — `Θ_ε` is integrable, for every `ε > 0`. Not a separate Gaussian
  computation but a *consequence of the normalization*: Bochner integration assigns `0` to a
  non-integrable function (`MeasureTheory.integral_undef`) and `integral_thetaepsHeat` says the
  integral is `1`. Recorded because the composites this file already had
  (`integrable_thetaepsHeat_mul_fiber`, `integrable_thetaepsHeat_mul_gevrey`) are about
  *products*, so a consumer needing the kernel alone — e.g. `Limit.InitialClass.hintin`, which
  dominates a bounded fibre by it — had nothing to cite.
- `sqrt_integral_thetaepsHeat_sq` — `‖Θ_ε‖_{L²(ℝ^n)} = (8πε²)^{-n/4}`, the Cauchy-Schwarz factor
  of `lem:P11-field-bound-flat`; sympy-verified at `n = 1`.

## Mathematical role
Fixes the Gaussian normalization for the whole P11 packet. `FieldTrace.thetaepsFourier` is the
honest forward transform of `ϑ_ε` under the D1 convention and is **not** a probability density:
`∫ϑ̂_ε = (2π)^n`. P11 states identities (`prop:P11-volterra-flat`) and uses `∫Θ_ε = 1` in four
items, so the factor is removed once, here, rather than carried as a `(2π)^{-d}` through every
P11 constant. Both kernels are kept: `thetaepsFourier` is the transform and carries the whole
derivative/`L¹` API of `FiberSobolev/GaussianKernelBounds.lean`.

## Compatibility notes
This is the resolution of `_formalization/deferrals.yaml#MATH-P10-Jeps-2pi` on that entry's own
branch (a), *arithmetically*: `thetaepsHeat_eq_bare_transform_smul` is the identity the entry asks
for. The entry itself stays **open** until slice 3 rewrites `Jeps`'s body against `thetaepsHeat`
and corrects the published `eq:P00A-density-trace` divergence row; nothing here touches `Jeps`.

The file imports **only** Mathlib. That is a structural requirement, not a preference: slice 3
makes `Base/FieldTrace/Defs.lean` import this module, so any import of `Defs.lean` or of anything
downstream of it (in particular `FiberSobolev/*`) would be an import cycle. The blueprint
scheduled items 6-8 in this same file; they are in
`LandauDamping/Base/GevreySymbol/GaussAbsorption.lean` instead, for exactly that reason.

## Downstream users
`LandauDamping/Base/GevreySymbol/GaussAbsorption.lean` (items 6-8),
`LandauDamping/Gevrey/Density/Initial.lean` (item 12); and, in the P11 repair slice, the rewritten
`FieldTrace.Jeps`.

## Deferred tasks
`PROM-P11-symbol`. Namespace `FieldTrace`, matching the kernel it sits beside; no Landau-damping
parameter enters, so the move is textual.
