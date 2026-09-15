---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalScatData.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalScatData
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p15-epsilon-limit-scattering
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - scattering
  - global-carrier
---

# `LandauDamping/Limit/EpsilonLimit/GlobalScatData.lean`

R11 **Part B**: the remaining pointwise fields of `Limit.ScatteringData` at the scattering
carrier, and the time-uniform envelope bound the Duhamel field needs.

## Main definitions

There are none.

## Main theorems

- `xscatNorm_congr_ae` — `Limit.xscatNorm` sees only the almost-everywhere class, which is how
  the Duhamel increment transfers from the `L^2`-selected family to the carrier.
The names below are declared in the `Limit.GlobalEquationFamily` namespace.

- `streamDensityNorm_le`, `streamDensityNorm_le_of_family` — the time-uniform bound on the streaming density norm, at the carrier and read off a given scale family.
- `scatFamilyInputs` — the three qualitative inputs, read off a given scale family through the horizon pin.
- `summable_weighted_scatCoeff_sq` — the bundle's `hstream`, at every real time.
- `polysumm_scatCoeff` — the bundle's `hpolysumm`, at every real time.
- `integrableOn_streamFieldEnvelope` — `Limit.GlobalEquationFamily.globalDuhamelIncrement`'s `henv`.

## Mathematical role

Three things stand between the regularity fields and the bundle, and all three are about
*negative* time or about the **envelope**.

`hstream` and `hpolysumm` are asked at **every real** `t`, where the carrier's own fields are
proved at `t >= 0`; below the origin the carrier vanishes by construction
(`Limit.GlobalEquationFamily.globalCoeff_of_neg`), so both are the zero family there.

`globalDuhamelIncrement` asks for local integrability of the mode-sum field envelope, which is
measurability (landed) plus a **time-uniform** bound on `Limit.streamDensityNorm`. The same
`l^2_k` estimate that gives `hstream` produces it: the constant is `Csup` at the radius
`lambda(t)`, and `Csup` is monotone in the radius (`FieldTrace.Csup_mono_mu`) while `lambda` is
antitone, so the bound at `lambda(0)` serves every time at once.

## Interval and regime

Every real `t` for the two summability fields; `t >= 0` for the envelope bound; `d < 2q`,
`q <= floor m`.

## Downstream users

`Limit/EpsilonLimit/GlobalScatBundle.lean`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
