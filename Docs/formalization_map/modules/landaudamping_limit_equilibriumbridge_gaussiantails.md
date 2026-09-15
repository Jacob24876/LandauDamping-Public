---
module_path: LandauDamping/Limit/EquilibriumBridge/GaussianTails.lean
import_path: LandauDamping.Limit.EquilibriumBridge.GaussianTails
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - analytic-weight
  - gaussian
---

# Analytic-weighted tails of the Gaussian velocity profile

## Main definitions

- `gaussCoordFactor` — the single-coordinate Gaussian factor `t |-> 1 * e^{-t^2/2}`, written in the exact shape `FieldTrace.iterate_deriv_constGauss` consumes so that the coordinate product of `d` copies is `e^{-||zeta||^2/2}`.

## Main theorems

- `contDiff_gaussCoordFactor`, `contDiff_iterate_deriv_gaussCoordFactor` — the factor and each of its iterated 1-D derivatives are `C^infinity`.
- `witnessGaussianX_eq_prodCoordFun` — **the one structural idea**: `e^{-||zeta||^2/2} = prod_i e^{-zeta_i^2/2}` on `Geometry.X d`, by `FieldTrace.normSq_xToEuclidean`. Everything else in the module follows from this line.
- `iteratedCoordDerivX_witnessGaussianX` — multi-index derivatives of the profile factor coordinatewise, via `FieldTrace.iteratedCoordDerivX_prodCoordFun`.
- `iteratedCoordDerivX_witnessGaussianX_add` — derivatives compose additively on the profile, `d^alpha(d^beta f0hat) = d^{alpha+beta} f0hat`; coordinatewise this is `Function.iterate_add_apply` on `deriv`. This is what lets the shifted families of `Limit.AnalyticMomentDatum` be handled by the same estimate as `beta = 0`.
- `contDiff_witnessGaussianX_deriv` — every multi-index derivative of the profile is `C^infinity`.
- `integrable_normPow_deriv_gaussCoordFactor` — the 1-D estimate: `||(d/dt)^m e^{-t^2/2}||^n e^{b t^2}` is integrable whenever `b < n/2`. The Hermite closure makes the derivative `(polynomial) e^{-t^2/2}`, its `n`-th power a polynomial against `e^{-n t^2/2}`, and `b < n/2` leaves a positive Gaussian rate (`FieldTrace.integrable_polyGauss`).
- `integrable_normPow_gaussDeriv` — the `d`-dimensional version, from the 1-D one by `volume_pi` and `Integrable.fintype_prod`. Working on the sup-normed `X d` rather than on `EuclideanSpace` is exactly what makes those two apply; `Base/FieldTrace/FiberSobolev/GaussianKernelBounds.lean`'s docstring records the same decision for the mollifier kernel.
- `mul_le_two_sq_add_sq_div_eight` — `lam s <= 2 lam^2 + s^2/8`, i.e. `(s - 4 lam)^2 >= 0`. The one scalar inequality that makes a Gaussian beat an exponential-linear weight.
- `exp_mul_jbr_le_exp_normSq_div_eight` — the weight absorption `e^{lam<zeta>} <= e^{lam + 2 lam^2} e^{(sum_i zeta_i^2)/8}` for `0 <= lam`: the bracket is at most `1 + ||zeta||` (`jbr_le_one_add_norm`), and the surviving Gaussian rate is `1/2 - 1/8 = 3/8 > 0`.
- `integrable_expMulJbr_mul_normPow_gaussDeriv` — **the module deliverable**, carrying the power `n`: `e^{lam<zeta>} ||d^mu e^{-||zeta||^2/2}||^n` is integrable at every multi-index `mu`, every `0 <= lam` and every `1 <= n` (the requirement being `1/8 < n/2`).
- `continuous_expMulJbr_mul_gaussDeriv` — continuity of the weighted derivative, for the measurability side conditions.
- `integrable_expMulJbr_mul_gaussDeriv`, `memLp_expMulJbr_mul_gaussDeriv` — the `n = 1` and `n = 2` instances, the second at radius `2 lam` because `(e^{lam<zeta>}||g||)^2 = e^{2 lam<zeta>}||g||^2`. These two are what `EquilibriumBridge/PhysicalDatum.lean` consumes.

## Mathematical role

The single analytic fact behind the inhabitation of `Limit.AnalyticMomentDatum`: the `hreg` field
asks for an `S3RegX` bundle for `e^{lam0<eta>}` times the Gaussian profile, and the `hL2` field for
the `e^{lam0||xi||}`-weighted `L^2` bound. Both reduce, after Leibniz, to a finite sum of
`e^{lam0<zeta>} ||d^mu f0hat(zeta)||`, which is what this module puts in `L^1 cap L^2`.

**No radius condition on `lam`.** A Gaussian decays faster than any exponential-linear weight
grows, so every statement here holds at every `0 <= lam` — which is why the witness in
`PhysicalDatum.lean` exists at cleanLD's own `lam0` with nothing reserved, matching the "no radius
is spent" finding the R3 packet recorded for `lem:P11-sup`.

## Downstream users

`Limit/EquilibriumBridge/PhysicalDatum.lean` only.

## Compatibility notes

Stated on `Geometry.X d` throughout, deliberately: `volume_pi` and `Integrable.fintype_prod` need
the literal `Pi` structure of `Fin d -> R`, and `EuclideanSpace R (Fin d)` is `WithLp 2 (Fin d -> R)`
whose volume is defined *through* the re-norming. `FieldTrace.xToEuclidean_measurePreserving`
transfers to `EuclideanSpace` where an `E`-side statement is wanted, which is what
`PhysicalDatum.lean`'s `hL2` does.

## Deferred tasks

- No `alignment:` rows: nothing here formalizes a labelled source statement. Every declaration is
  `faithfulness: helper` in the blueprint's sense — the decay estimates behind an inhabitation
  witness.
- `mul_le_two_sq_add_sq_div_eight` mentions no Landau-damping object and is `AnalysisBase`
  material; it is recorded on register entry `PROM-R3-equilibrium-bridge-general` and kept in the
  paper layer for now, on the same measured reason that entry already gives for six sibling
  lemmas.
