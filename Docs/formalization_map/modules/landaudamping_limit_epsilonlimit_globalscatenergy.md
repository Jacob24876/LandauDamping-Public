---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalScatEnergy.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalScatEnergy
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:P15-limit-bounds
    declaration: Ener_eps_scatCoeff_le
    status: partial
    divergence: "The energy half of `eq:P15-limit-bounds` at the global coefficient carrier, with
      the cardinality factor `#{|alpha| <= floor m}` that the landed Fatou passage
      `Limit.EpsilonLimitSetup.limit_Ener_le_card_mul` introduces, and with the `eps`-uniform
      regularized bound carried as a hypothesis rather than re-derived."
  - label: eq:P15-limit-bounds
    declaration: enerFun_scatCoeff_le
    status: partial
    divergence: "The same bound read at one time rather than as the running supremum, with the
      same cardinality factor and the same carried hypothesis."
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - scattering
  - global-carrier
  - energy
---

# `LandauDamping/Limit/EpsilonLimit/GlobalScatEnergy.lean`

R11 **Part B**: `Limit.ScatteringData.enerPointwise` and `enerBound` at the scattering carrier.

## Main definitions

There are none.

## Main theorems

The names below are declared in the `Limit.GlobalEquationFamily` namespace.

- `enerFun_globalMoment_le` — the retained energy of the global `L^2`-selected moment family at one time.
- `enerFun_scatCoeff_le` — the bundle's `enerPointwise`.
- `Ener_eps_scatCoeff_le` — the bundle's `enerBound`.

## Mathematical role

`EnergyBootstrap.enerFun` sums over `multiIndexLeDeg d (floor P.m)` -- the **full** retained
range, fixed by the parameter set and untouchable by any structure parameter of
`Limit.ScatteringData`. The pointwise `eps`-limit is only known to exist on `|alpha| + q <= floor
m`, so an energy statement about it alone is not available at the top `q` orders.
`Limit.GlobalEquationFamily.scatCoeff` is the `L^2`-selected moment there, and `gevreyNormB` sees
only the almost-everywhere class, so the sum is the one
`Limit.EpsilonLimitSetup.limit_enerFun_le_card_mul` already bounds. That is the whole reason the
carrier is a hybrid.

The `eps`-uniform hypothesis is asked **eventually** as `eps -> 0`, not at every scale: the Fatou
passage only reads the germ at the origin, and the regularized budget is only available on the
regularization window `(0, eps_1]`.

## Interval and regime

Every `t >= 0` for `enerPointwise`; every `T >= 0` for `enerBound`; `d < 2q`.

## Downstream users

`Limit/EpsilonLimit/GlobalScatBundle.lean`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
