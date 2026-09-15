---
module_path: LandauDamping/Limit/EquilibriumBridge/Datum.lean
import_path: LandauDamping.Limit.EquilibriumBridge.Datum
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: p07-energy-linear-background
alignment:
  - label: ass:P07-f0
    declaration: AnalyticMomentDatum
    status: partial
    divergence: "Carries `ass:P07-f0`'s velocity-moment naming predicate at **two** levels
      (`hvel alpha beta k : d^alpha (f0 beta)_k = i^{|alpha|}(f0 (alpha+beta))_k`) rather than the
      landed one-level `IsVelocityMomentFamily`, together with spatial homogeneity; the one-level
      predicate is recovered as `hvelFamily`. The second level is not a strengthening of the source
      -- it holds for any Schwartz `f0` -- but it is more than `IsVelocityMomentFamily` states, and
      it is what the gradient leg of `hG0bd` needs. The family is **carried, not constructed** from
      a smooth physical `f0` of `v`: see the `thm:MV` row on
      `landaudamping_limit_equilibriumbridge.md`."
tags:
  - equilibrium
  - velocity-moments
  - analytic-weight
---

# `cleanLD.tex`'s `f0` hypothesis as a structure, and what it already implies

## Main definitions

- `AnalyticMomentDatum` — `cleanLD.tex` `thm:MV`'s equilibrium hypothesis in the shape the coefficient carrier can state it: five fields, being the two-level velocity-moment naming equation `hvel`, spatial homogeneity `hhom`, the order-`q` `S3` regularity bundle `hreg` for the weighted fibres of `f0 beta` at `|beta| <= 1`, the `e^{lam0||.||}`-weighted square-integrability `hL2` of every moment of order `<= q + 1`, and `hsm`, `C^infinity` of the bare zeroth fibre at the zero mode. The displayed inequality itself is **not** a field: it carries the free parameter `delta0` and stays a hypothesis of the constructor.

## Main theorems

- `AnalyticMomentDatum.hvelFamily` — the landed one-level `FieldTrace.IsVelocityMomentFamily`, from the two-level equation at `beta = 0`.
- `AnalyticMomentDatum.hvelShift` — **the reason `hvel` is carried at two levels**: the shifted family `alpha |-> f0 (alpha + beta)` is again a velocity-moment family, and its zeroth member is `f0 beta`, so `lem:P11-sup` applied to it bounds the `beta`-th moment pointwise.
- `AnalyticMomentDatum.hregShift` — the `S3` bundle of that shifted family, from `hreg` at `beta`.
- `AnalyticMomentDatum.contDiffX`, `AnalyticMomentDatum.contDiffE` — `f0 0 0` is `C^infinity`, first on the sup-normed carrier and then on `EuclideanSpace` by the change of norm. **`contDiffX` is now the `hsm` field.** It read the smoothness off `hreg` (dividing the bundle's smooth weighted product by the smooth positive weight, `FieldTrace.contDiff_coeff_of_weightMul`) until item (a) of `MATH-R9-limit-class-membership` finitized `FieldTrace.S3RegX` on 2026-09-06; that route now yields only `C^{q+2}`, which does not serve `continuousMoment`, quantified over unbounded multi-index order. `hsm` is not a new hypothesis -- it is exactly what `hreg`'s first conjunct used to assert -- and all three producers (Gaussian, scaled Gaussian, smooth profile) discharge it for free.
- `AnalyticMomentDatum.continuousMoment` — **every moment fibre is continuous, and none of it is a hypothesis**: `f0 alpha 0` is `i^{-|alpha|} d^alpha (f0 0 0)` by the naming equation, and coordinate derivatives of a `C^infinity` function are `C^infinity`. This is what supplies `EquilibriumClass.hf0meas` and every measurability side condition downstream.
- `AnalyticMomentDatum.hL2analytic` — the `Psi`-weighted integrability `lem:P11-sup` consumes, derived from cleanLD's own `e^{lam0||.||}`-weighted one: the two weights differ by the bounded factor `e^{lam0}`, and `continuousMoment` supplies the measurability.

## Mathematical role

Isolates the hypothesis side of R3 so that the estimate (`EquilibriumBridge/Embedding.lean`) and the
constructor (`Limit/EquilibriumBridge.lean`) each read one name. Two design points are load-bearing.

### The family is carried, not constructed

`FieldTrace.IsVelocityMomentFamily`'s own docstring records why: for abstract `L^2` data the product
`v^alpha * g` need not be in `L^2`, so the family must be carried as a binder together with its
naming equation rather than defined. `AnalyticMomentDatum` follows that landed convention. The
consequence for fidelity — that `thm:MV` quantifies over a smooth physical `f0` of `v` while this
quantifies over a coefficient family — is recorded as the `thm:MV` divergence row on
`landaudamping_limit_equilibriumbridge.md`, and is the remaining half of register entry
`MATH-MAIN-equilibrium-public-bridge`.

### Two levels of naming, and why

`hvel` is quantified over a *pair* `(alpha, beta)` of multi-indices. At `beta = 0` it is the landed
predicate; at `|beta| = 1` it makes the shifted families velocity-moment families in their own
right, which is the only route from `lem:P11-sup` (which bounds a family's *zeroth* member) to a
pointwise bound on the **first** velocity moments. Those first moments are exactly the coordinate
derivatives of `f0hat`, hence exactly what `hG0bd`'s `<zeta> ||grad f0hat||` needs.

## Downstream users

`Limit/EquilibriumBridge/Constants.lean` (items 3 and 5) and `Limit/EquilibriumBridge.lean`
(items 4 and 6).

## Compatibility notes

The structure is a `Prop` — every field is one — so it costs nothing to carry alongside
`EquilibriumClass`, which is a structure in `Type`.

## Deferred tasks

- The constructive physical-to-coefficient family (`f0 alpha := Fourier((-2pi v)^alpha f0)`, with
  `ass:P07-f0`'s naming equation then proved rather than assumed) is **not** built here; register
  entry `MATH-MAIN-equilibrium-public-bridge`, narrowed by this packet.
- **THE VACUITY RISK IS CLOSED (2026-09-04).** This bullet previously read "`AnalyticMomentDatum`
  is not inhabited in this repository", and that is no longer true:
  `Limit.analyticMomentDatum_gaussian` (`Limit/EquilibriumBridge/PhysicalDatum.lean`) supplies all
  four fields at the Gaussian `Volterra.Resolvent.witnessGaussian`, at every order `q` and every
  radius `0 <= lam0`, and `Limit.gaussianMomentFamily_zero_zero_ne_zero` is the nondegeneracy — so
  the witness is not the degenerate all-zero datum. The missing field was `hreg`, the `S3RegX`
  bundle for `e^{lam0<eta>}` times a Gaussian; it is Leibniz against the landed weight-derivative
  bound over `EquilibriumBridge/GaussianTails.lean`'s `L^1 cap L^2` tails.
- **Why this page stays `partial` anyway.** Not for the witness test — that now passes — but for
  the fidelity gap the `thm:MV` row on `landaudamping_limit_equilibriumbridge.md` records: the
  family is carried with its naming equation rather than constructed from a smooth physical `f0` of
  `v`, so `thm:MV`'s "for every smooth `f0`" is still not the quantifier. That is the remaining
  half of `MATH-MAIN-equilibrium-public-bridge`, and this page becomes `production` when it closes.
