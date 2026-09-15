---
module_path: LandauDamping/Physical/ProfileIntegral.lean
import_path: LandauDamping.Physical.ProfileIntegral
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - velocity-moments
  - free-transport
---

# The competitor's coefficient is the integral of its own derivative

## Main theorems

- `PhysicalCompetitor.integrable_profileIntegrandDeriv` — the profile's time derivative is
  integrable on the time-position-velocity product. This is the **only** hypothesis Fubini needs,
  and it is strictly weaker than a dominating function.
- `PhysicalCompetitor.physCompetitorFamily_sub_eq_intervalIntegral` — **the item**: the
  competitor's coefficient increment is the interval integral of the coefficient of the profile's
  time derivative.
- `norm_physCompetitorFamily_le` — the competitor's family is bounded by the `L^1` norm of its own
  moment, uniformly in the frequency.
- `PhysicalCompetitor.exists_lipschitz_physCompetitorFamily` — the coefficient is **Lipschitz** in
  time, uniformly in the frequency, with the constant bound before the times and the frequency.

## Mathematical role

This is the FTC-Fubini route's conclusion (`MATH-R10-time-derivative-route`), and it replaces
blueprint item 19.25's approved domination route, which is unavailable at a physical competitor.
Nothing here is a dominated-convergence argument: the two inputs are FTC on each fibre followed by
Fubini, and the uniform `L^1` bound that makes the derivative integrable on the product.

The Lipschitz corollary is what makes the coefficient continuous in time without any further
argument -- a function whose increment is an integral of a bounded integrand moves at most
linearly -- and it is the input the continuity of the right-hand side will need when the second
half of the fundamental theorem of calculus is applied.

## Interval and regime

Every `d`, `K`, `L`, multi-index with `2 <= K`, the class floors `5d + 6 <= K`, `2d + 4 <= L`,
degree at most `L` and the Cauchy-Schwarz slack; every closed subinterval of the open horizon;
every lattice and velocity frequency. The kernel hypothesis is `cleanLD.tex`'s own decay bound.
No smallness, no Gevrey, no epsilon.

## Downstream users

Blueprint item 19.30 (`heqn`) -- what remains between this identity and the equation is the
continuity of the right-hand side plus the second half of the fundamental theorem of calculus.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- `heqn` itself is not in this module: it needs the continuity in time of
  `physCompetitorFamily (dsProfile f0 F sigma) alpha k eta`, which is a separate argument through
  the lattice series.
