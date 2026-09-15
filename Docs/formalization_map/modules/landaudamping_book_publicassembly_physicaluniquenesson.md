---
module_path: LandauDamping/Book/PublicAssembly/PhysicalUniquenessOn.lean
import_path: LandauDamping.Book.PublicAssembly.PhysicalUniquenessOn
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - public-assembly
---

# Item 20.4 — a physical competitor equals the epsilon-limit's classical solution

## Main theorems

- `EpsilonLimitEquationSetup.classicalSolution_eq_of_physicalCompetitor` — any classical solution
  in the physical class on `[0, T₁)` agreeing with the constructed solution at time zero agrees
  with it at every point of `[0, T] × 𝕋^d × ℝ^d`, for every `T < T₁`.

## Mathematical role

The internal face of the physical uniqueness clause; `Limit.EpsilonLimitEquationSetup` appears in
the statement, so item 20.5 is the public one. The chain is: item 19.32 turns the competitor into
a horizon class member; item 20.3 turns the physical initial-datum hypothesis into the coefficient
one; item 20.2 gives `coeffMeasure`-a.e. equality of the retained moment coefficients on the
horizon; item 19.11 upgrades that to an everywhere equality of the two reconstructions; item 19.9
identifies the competitor's reconstruction with its own profile at almost every position; and
`Limit.eq_of_ae_boxMeasure_of_continuous_of_periodic` recovers the null set of positions, both
sides being continuous and `2π`-periodic there.

The equilibrium summand cancels exactly: `Limit.EpsilonLimitEquationSetup.classicalSolution`
carries `ν_d⁻¹` and `Limit.profileReconstruction_velocityDilate` carries `ν_d`. Undoing the shear
at `z = x − t·v` finishes.

## Interval and regime

`t ∈ Set.Icc 0 T` with `0 ≤ T < T₁`; the class floors `Limit.physClassFloorK d ≤ K`,
`Limit.physClassFloorL d ≤ L`; the moment budget `d/2 < n_q`, `d < 2n_q`, `2n_q ≤ n`,
`n_q + 2 + n_q ≤ ⌊P.m⌋`, and item 19.19's `L`-floor budget `n + 2 ≤ L`, `d < 2(L − (n+2))`.
No smallness and no Gevrey radius on the competitor side.

## Downstream users

`LandauDamping/Book/PublicAssembly/PhysicalUniqueness.lean` (items 20.5 and 20.6).

## Deferred tasks

- The two horizons are the resolution recorded in `MATH-R10-competitor-htime-endpoints`; the
  source states the classical-solution property on a half-open interval, so nothing is lost.
- No `sorry`, no `admit`, no custom `axiom`.
