---
module_path: LandauDamping/Limit/SourceApproximation/FourierCutoff.lean
import_path: LandauDamping.Limit.SourceApproximation.FourierCutoff
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
---

# Fourier normalization of the Gaussian cutoff

## Main declarations

- `fourier_thetaepsHeatC` — the normalized heat kernel has Fourier transform `exp (-(4 * pi² * eps² * ‖w‖²))` in Mathlib's convention.
- `inverseVelSlice_heatConvolution` — convolving an integrable coefficient with this kernel multiplies its physical inverse synthesis by `exp (-eps² * ‖v‖²)`.

## Mathematical role

These identities relate the quantitative frequency approximation to the actual physical Gaussian
cutoff. The prefactor is fixed by the kernel's unit mass, and the inverse frequency dilation
cancels the `2*pi` factor exactly. The coefficient requires only integrability.
