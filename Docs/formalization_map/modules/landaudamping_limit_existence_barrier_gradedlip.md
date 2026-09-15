---
module_path: LandauDamping/Limit/Existence/Barrier/GradedLip.lean
import_path: LandauDamping.Limit.Existence.Barrier.GradedLip
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20
  - barrier
  - graded
  - regularity
---

# `LandauDamping/Limit/Existence/Barrier/GradedLip.lean`

P20 graded barrier, blueprint §10 item 19: **the time regularity a graded Duhamel solution has by
virtue of being one**, and the continuity of the graded Grönwall's unknown that follows from it.

## Main theorems

- `envBound_momentOf_sub_of_duhamel` — a graded Duhamel solution with an a-priori graded envelope is
  **uniformly time-Lipschitz at every velocity-moment order**, at
  `Limit.rhsMomentBound` read at the monotone hull of that envelope. This is
  `Limit.RegIterZero.hlip` / `Limit.RegIterHi.hlip` **without the class**.
- `continuousOn_envSupOrder_momentOf` — the order-`n` envelope
  `Limit.envSupOrder q0 n (momentOf w s)` is continuous in time on the closed window. This is
  everything the scalar Grönwall `Limit.le_mul_exp_of_integral_le` asks of its unknown.

## Mathematical role

The barrier quantifies over an arbitrary `w` carrying only the four `hbarrierHi` conjuncts, so it
can build **neither** a `Limit.RegIterZero` nor a `Limit.RegIterHi`: the graded class additionally
needs a `Limit.PicardSetupHi`'s radius, base time and budget, none of which the barrier has. The one
class field that is actually spent downstream is therefore produced directly here, exactly as
`Limit.regIterZero_of_duhamel` does at order `0`.

The mechanism is the Duhamel identity read as an increment. Subtracting it at `t'` from it at `t`
cancels the datum and leaves `momentOf w t beta - momentOf w t' beta = int_{t'}^{t} R_eps[f0](s, .)_beta`,
whose integrand carries the uniform envelope of `Limit.envBound_regProfileRhs_of_graded` (blueprint
item 16); `Limit.envBound_intervalIntegral_sub` — the pointwise substitute for Minkowski's integral
inequality — converts that into `L(|beta|).|t - t'|`.

The second theorem feeds the first into `Limit.envSupOrder_le_add_of_sub` and closes with
`LipschitzOnWith.of_dist_le_mul`. It is `Limit/Existence/Barrier/EnvGrowth.lean`'s `hYlip`/`hYcont`
block one grading up, with `Limit.envSup` replaced by `Limit.envSupOrder`.

## Compatibility notes

- **`Limit.monoHull` is load-bearing, not decoration.** Item 16 needs its budget to be monotone,
  nonnegative and `>= 1` at order `0`; GATE P20-C branch (C-i')'s a-priori local envelope is an
  arbitrary `S : N -> R` with none of the three. The hull supplies all three and dominates `S`, and
  the resulting Lipschitz constant is larger than the sharp one — which nothing downstream cares
  about, since it is spent only on continuity.
- **`MATH-P20-barrier-q0-threshold` does NOT bind this module.** Order `0`'s time modulus goes
  through `Limit.envBound_mixedCoeffL2` and therefore needs `d < q0`; item 16 is a pure envelope
  estimate that never enters `L^2`, so `0 <= q0` suffices here. This is a genuine difference
  between the two gradings, not an oversight.
- **Nothing here is restricted to the open window.** The estimate is an integral bound, not a
  derivative, so the closed two-sided window `[-sigma, sigma]` is available throughout — which is
  what lets `Limit/Existence/Barrier/GradedGrowth.lean` skip the open-to-closed transfer that
  order `0` needs.
- `Limit.envSupOrder_le_add_of_sub` carries a `0 <= D` hypothesis (the `d = 0` correction recorded
  on `Limit/Existence/Barrier/OrderSup.lean`), so the Lipschitz constant's nonnegativity is
  discharged explicitly by `Limit.rhsMomentBound_nonneg`.
- No `alignment:` rows: both statements are bridges of the formalization — the time regularity of a
  solution of `prop:P00-continuation`'s integral equation — and carry no label of their own.
  `source:` is set because the module exists only to serve that proposition's graded form.

## Downstream users

`Limit/Existence/Barrier/GradedGrowth.lean` (blueprint item 21), which spends
`continuousOn_envSupOrder_momentOf` inside every step of its induction over the total order.

## Deferred tasks

None. Both statements are unconditional given the `hbarrierHi` conjuncts.
