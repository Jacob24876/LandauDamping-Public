---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalScatBundle.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalScatBundle
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: prop:P15-scattering
    declaration: globalScatteringData
    status: partial
    divergence: "The bundle's two pointwise regularity fields are asked on the retained range
      `|alpha| <= mrange` with `2*mrange + 2 + q <= floor m` and at nonnegative times, and its
      density-trace derivative is two-sided only at positive times, with the forward endpoint
      supplied separately by GlobalTraceEndpoint, where the source asks all three at every
      multi-index and every real time; and the density half of `eq:P15-limit-bounds` carries
      `thm:MV`'s own mean-zero hypothesis `hzero`, without which the field `rhoTail` is false at
      this carrier."
  - label: thm:P15-damping
    declaration: globalScatteringData
    status: partial
    divergence: >-
      Polynomial damping is exported for the pinned coefficient carrier at every nonnegative
      time, whenever d < 2*qsup and qsup+1 <= mrange. The supplier retains its moment budget
      and mean-zero assumption. Identification with the source's physical norms belongs to
      the subsequent physical reconstruction/comparator packets.
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - scattering
  - global-carrier
---

# `LandauDamping/Limit/EpsilonLimit/GlobalScatBundle.lean`

R11 **Part B, item B14**: `Limit.ScatteringData` at the global coefficient carrier.

## Main definitions

There are none.

## Main theorems

- `globalScatteringData` — `Limit.GlobalEquationFamily.globalScatteringData`: the bundle, its coefficient and density-derivative pins, and P15's polynomial damping estimate on every nonnegative time.

## Mathematical role

**This is what `MATH-R6-scatteringdata-unconstructed` and `MATH-R10-global-scatteringdata` ask
for**: a `Limit.ScatteringData` at this project's own solution rather than at the all-zero family,
which is what makes `Limit.weighted_scattering_rate` -- hence `thm:MV`'s scattering clause -- a
statement about the constructed `eps` limit.

Every field is a lemma of `Limit/EpsilonLimit/GlobalScat*.lean`, of
`Limit/EpsilonLimit/GlobalStream.lean`, of `Limit/EpsilonLimit/GlobalDensityTail.lean` or of
`Limit/EpsilonLimit/GlobalIncrement.lean`, read at
`Limit.GlobalEquationFamily.scatCoeff`; the content of this module is the record literal and the
arithmetic that reconciles the constants.

The two energy budgets are asked separately because they play different roles: the `eps`-scaled
one (`henerE`, eventual in `eps`) is what gives the scattering display its `eps_0` prefactor
through `enerPointwise`/`enerBound`, while the class-constant one (`henerD`, at every scale) is
what the Duhamel increment's constant is built from and does not need to shrink with the datum.

## Interval and regime

`d < 2q`, `q <= floor m`, `1 + q <= floor m`, `d/2 + 2 <= floor m`, `2*mrange + 2 + q <= floor m`,
`N_scat + 1 <= floor m`.

## Downstream users

`Book/PublicAssembly/GlobalFourClause.lean`, hence `thm:MV`'s scattering clause.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- R12 Packet A raises the public moment floor to `3*(d/2)+7` and instantiates
  `mrange = d/2+2`, `q = d/2+1`, `Nscat = m-1`. P15's current and damping estimates are now
  available at this carrier (`MATH-R11-damping-chain-at-eps-limit`). The general finite-range
  disclosure remains `DEC-R11-scatteringdata-scope`; no all-order regularity is claimed.
