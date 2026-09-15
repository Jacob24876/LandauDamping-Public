---
module_path: LandauDamping/Limit/EquilibriumBridge/SchwartzEnvelopes.lean
import_path: LandauDamping.Limit.EquilibriumBridge.SchwartzEnvelopes
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - schwartz
  - polynomial-envelope
---

# Polynomial envelopes for Schwartz equilibrium moments

## Main definitions

- `schwartzMomentEnvTerm` — a nonnegative bound for one velocity moment, built from the zero-order
  and order-`ceil(max q 0)` Schwartz seminorms of its Fourier transform.
- `schwartzMomentEnvConst` — the sum of these terms over all multi-indices of total degree at most
  `N`.

## Main theorems

- `schwartzMomentEnvTerm_nonneg` — every individual budget is nonnegative.
- `schwartzMomentEnvConst_monotone` — the finite prefix sum increases with the retained order.
- `exists_envBound_analyticMomentFamilyOfSchwartz` — for every real polynomial order `q`, one
  monotone budget bounds every moment of `analyticMomentFamilyOfSchwartz` in `Limit.EnvBound`.

## Mathematical role

Only the zero spatial mode is present. At that mode the moment is a unit complex factor times the
Fourier transform of `momentSchwartz alpha f0`. The Japanese bracket to the real power `q` is
bounded by an integer power, and `(1 + ‖eta‖)^n` is split into the two Schwartz seminorms. Every
nonzero spatial mode vanishes by definition.

## Downstream users

Packet C's public datum assembly uses the headline theorem to construct the polynomial equilibrium
budget instead of requesting it from the user.

## Compatibility notes

The result is global in velocity frequency, allows arbitrary real `q`, and is uniform at each total
moment order through a monotone finite sum. No analytic radius, time, or smallness hypothesis is
used.

## Deferred tasks

- No `alignment:` row is attached here. The declaration supplies an internal envelope required by
  the construction; it does not transcribe a separately labelled display in `cleanLD.tex`.
