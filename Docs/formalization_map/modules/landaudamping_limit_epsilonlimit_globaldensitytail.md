---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalDensityTail.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalDensityTail
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:P15-limit-bounds
    declaration: GlobalEquationFamily.rhoTail_le_of_family
    status: partial
    divergence: "The density half of `eq:P15-limit-bounds` at the global coefficient carrier,
      carrying `thm:MV`'s mean-zero hypothesis as the explicit antecedent `hzero` (the
      total-mass mode vanishes at every nonnegative time) -- without it the full-lattice sum
      `Limit.streamDensityNorm` diverges against the growing time weight and the field is false;
      the three `eps`-uniform licences about the regularized family are hypotheses here rather
      than re-derived."
  - label: eq:P15-limit-bounds
    declaration: GlobalEquationFamily.rhoBound_le_of_family
    status: partial
    divergence: "The same, in the junk-tolerant real form `Rho_eps <= 2 K_rho eps0` on one
      horizon rather than the `ENNReal` tail; it carries the same mean-zero antecedent and the
      same three licences."
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - scattering
  - global-carrier
  - density
---

# `LandauDamping/Limit/EpsilonLimit/GlobalDensityTail.lean`

R11 **Part B**: `Limit.ScatteringData.rhoTail` and `rhoBound` at
`Limit.GlobalEquationFamily.globalCoeff`.

## Main definitions

There are none; this module is estimates only.

## Main theorems

- `GlobalEquationFamily.rhoIntegrand_eq_of_zeroMode` — the two integrands are the same function
  when the total-mass mode vanishes.
- `GlobalEquationFamily.rhoMass_le_of_family` — the `ENNReal` density mass of the global carrier
  at every horizon.
- `GlobalEquationFamily.rhoTail_le_of_family` — the infinite-horizon `ENNReal` budget on
  `(t, infinity)`.
- `GlobalEquationFamily.rhoBound_le_of_family` — the real-valued horizon budget, from the mass.

## Mathematical role

`Limit.ScatteringData` carries the density budget twice: as `rhoBound`, a real bound on
`Rho_eps`, and as `rhoTail`, the junk-free `ENNReal` form on the tail. The second is the
load-bearing one (`Limit.modeWeight_tail_le`'s docstring says so explicitly: `Rho_eps` is a
`sqrt` of a `toReal` and returns the junk value `0` on a non-integrable family) and it implies
the first.

Three steps. **One**, the two integrands are the same function: `Limit.rhoIntegrand` sums over
the *punctured* lattice against `LandauDamping.streamSymbolA`, while `rhoTail`'s integrand is
`<tau>^{2b}` times the square of `Limit.streamDensityNorm`, which sums over the *full* lattice
against `CylinderFourier.sobolevGevreyWeight`; the weights agree
(`LandauDamping.Background.streamSymbolA_eq_sobolevGevreyWeight`) and the index sets agree exactly
when the zero mode vanishes. **Two**, at each integer horizon the Fatou passage
`Limit.EpsilonLimitSetup.limit_rhoMass_le_reg` turns P14's `eps`-uniform bound at the regularized
trace into a bound on the limit's mass. **Three**, `Set.Ioi 0` is the increasing union of the
`Set.Ioc 0 n`, so `MeasureTheory.setLIntegral_iUnion_of_directed` lifts step two to the whole
forward half-line.

## The mean-zero hypothesis is not optional

`Limit.streamDensityNorm` sums over the **full** lattice. At `k = 0` the streaming symbol is the
bounded `e^{lambda(tau)}` while the time weight `<tau>^{2b}` grows, and the total-mass mode is
*constant* in time (`Limit.EpsilonLimitSetup.limitCoeffRep_totalMass_eq_initial`). So if it were
nonzero the tail integral would be `+infinity` and `rhoTail` would be **false at every constant**.
`thm:MV` assumes `int h_in = 0` precisely to exclude that;
`Limit.EpsilonLimitSetup.limitCoeffRep_totalMass_eq_zero` is the coefficient-level reading of that
assumption at the `eps` limit (register `MATH-MAIN-mean-zero`). It is carried here as the
hypothesis `hzero`, and no bundle at this carrier can avoid it.

## Interval and regime

Every `t >= 0` for the tail; every integer horizon for the mass bound; `d < 2q`, `q <= floor m`
and `d/2 + 2 <= floor m`.

## Downstream users

R11 Part B's `Limit.ScatteringData` bundle at the global carrier, fields `rhoBound` and
`rhoTail`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `MATH-R11-rhoBound-uniform-source` is closed by this module together with
  `Limit/EpsilonLimit/RegTraceLimit.lean`: the `eps`-uniform `Rho_eps` bound did exist, at the
  regularized trace, and the missing step was the identification of the two limits.
