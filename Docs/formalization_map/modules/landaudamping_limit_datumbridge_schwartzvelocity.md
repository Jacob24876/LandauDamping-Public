---
module_path: LandauDamping/Limit/DatumBridge/SchwartzVelocity.lean
import_path: LandauDamping.Limit.DatumBridge.SchwartzVelocity
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - datum-bridge
  - schwartz-class
  - physical-side
---

# A velocity-only Schwartz profile is in the physical class at every order

## Main definitions

- `velMomentSchwartz` — `v^α·g` as a `SchwartzMap`: `Limit.momentSchwartz` divided by the constant
  it carries.

## Main theorems

- `integrable_norm_iteratedFDeriv_sq` — **every iterated derivative of a Schwartz map is in
  `L²(ℝ^d)`**, from `SchwartzMap.decay'` at the two orders `0` and `d+1`.
- `velMomentSchwartz_apply` — its defining identity.
- `memPhysSchwartz_velocityProfile` — **a velocity-only Schwartz profile lies in
  `Limit.MemPhysHkEll K L` at every pair of orders**, i.e. in `Limit.MemPhysSchwartz`.

## Mathematical role

`Limit.MemPhysSchwartz` is the datum bridge's smoothness hypothesis, and until this module the
only function known to satisfy it was `0`. The position leg costs nothing:
`physMoment α u = (v^α·g) ∘ Prod.snd`, so
`ContinuousLinearMap.iteratedFDeriv_comp_right` writes the product's iterated derivative as the
velocity one precomposed with `snd`, whose operator norm is at most `1`; the `L²` statement on
`Q_d × ℝ^d` then follows from the velocity one by `Integrable.comp_snd`, legitimate because the
box measure is finite.

The two `SchwartzMap.decay'` orders are `0` (a uniform bound on the derivative) and `d + 1` (its
polynomial decay); together they bound `⟨v⟩^{d+1}·‖∂^j g(v)‖²` uniformly, and `⟨v⟩^{-(d+1)}` is
integrable in `ℝ^d`.

## Downstream users

`LandauDamping/Limit/DatumBridge/GaussianDatum.lean`.
