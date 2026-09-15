---
module_path: LandauDamping/Limit/MomentShift.lean
import_path: LandauDamping.Limit.MomentShift
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
tags:
  - landau-damping
  - parameters
  - moment-range
  - epsilon-limit
---

# `LandauDamping/Limit/MomentShift.lean`

## Main definitions

- `extraMomentParameters` — `P` with its velocity-moment budget `m` replaced by `⌊P.m⌋ + 1`, every other field carried across untouched.

## Main theorems

- `extraMomentParameters_m` — the shifted budget, unfolded; deliberately not `@[simp]`.
- `floor_extraMomentParameters` — the shifted budget's floor is `⌊P.m⌋ + 1`; the only thing the shift moves.
- `lam_extraMomentParameters` — the Gevrey radius is definitionally unchanged, `lam` reading only `lamInf`, `a`, `delta`.
- `extraMomentParameters_sigma`, `extraMomentParameters_s`, `extraMomentParameters_sstar`, `extraMomentParameters_a`, `extraMomentParameters_lam1`, `extraMomentParameters_lamInf` — the analytic fields are `rfl`-stable, so `sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s` and `gevreyNormB` do not move.
- `extraMomentParameters_two_mul_floor_lt` — the dimensional threshold `d < 2⌊m⌋` survives the shift.

## Mathematical role

No estimate is proved here. The module makes public the device that
`Limit.Jeps_sub_xlow_le_of_extra_moment` (`Limit/RegCauchy/Rem.lean`) already used privately: run a
landed retained-range statement at a parameter set whose *only* change is one more velocity moment,
and read the conclusion back at the original `P`. Because `LDParameters`' analytic fields are all
carried across, every weight, radius and surrogate norm built from them is definitionally the same
object; the finite index set `MultiIndex.multiIndexLeDeg d ⌊P.m⌋` is the whole of what moves.

## Downstream users

`Limit/GlobalData/SolutionTop.lean`, where instantiating the glue theorem's `∀ Pp` quantifier at
`extraMomentParameters P` yields the three `GlobalData13` clauses one velocity moment higher at the
same constructed solution.

## Compatibility notes

`Limit/RegCauchy/Rem.lean` previously carried a `private` copy of this definition, written for
`Limit.Jeps_sub_xlow_le_of_extra_moment`. That copy was folded into this module in the same commit
that created it, so there is exactly one definition; `Rem.lean` now imports
`LandauDamping.Limit.MomentShift` and retains only `xlowNormLo_extraMomentParameters`, which is
genuinely its own.

`extraMomentParameters_m` is deliberately **not** `@[simp]`: rewriting `(extraMomentParameters P).m`
to the natural-number cast races `floor_extraMomentParameters`, and it is the floor that every
consumer wants (`Rem.lean`'s `xlowNormLo_extraMomentParameters` is the measured example).

## Deferred tasks

None.
