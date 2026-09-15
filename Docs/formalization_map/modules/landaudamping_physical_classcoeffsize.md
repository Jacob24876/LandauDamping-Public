---
module_path: LandauDamping/Physical/ClassCoeffSize.lean
import_path: LandauDamping.Physical.ClassCoeffSize
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - plancherel
  - uniqueness
  - physical-side
---

# The size of a class member's coefficient field

## Main theorems

- `lintegral_enorm_sq_eq_eLpNorm_sq` — the squared `L²` seminorm as a lower Lebesgue integral,
  stated for an arbitrary function so it applies before any `MemLp` is known.
- `periodicX2pi_iterate_coordDerivX_exactOrder` — periodicity of an iterated position derivative
  from `C^m` rather than `C^{m+1}`; the same one order of slack `Physical/CoeffPositionExact.lean`
  removes from the multiplier, removed here from the periodicity bookkeeping.
- `memLp_iteratedVelocityDeriv_physMoment` — the velocity twin of the landed position lemma.
- `physL2Data_physMoment`, `physL2Data_iteratedPositionDeriv`,
  `physL2Data_iteratedVelocityDeriv` — the three Plancherel-ready bundles.
- `physCoeffSizeConst` and its positivity — the size constant, depending on `d` and the
  derivative order alone.
- `weightedCoeffSq_physMomentCoeff_le` — **the headline**: the weighted coefficient square of a
  class member's moment, bounded by that constant times the squared class norm, with the constant
  bound before the member.
- `weightedCoeffSq_physMomentCoeff_ne_top`, `lintegral_sq_weighted_physMomentCoeff_ne_top`,
  `integrable_sq_weighted_physMomentCoeff`, `sobolevNormQ_physMomentCoeff_le` — the shapes
  `Limit.UnregClassOn`'s `hfin`, `hL2` and `hbound` are read from.

## Mathematical role

This is where `Physical/CoeffWeightedL2.lean`'s engine meets `Limit.MemPhysHkEll`. Every
hypothesis of the engine — the three `PhysL2Data` bundles and the two multiplier identities — is
discharged from the class plus fibrewise periodicity in position, which is the only thing the
class itself does not carry and which a physical competitor supplies.

**Finiteness is proved before, and separately from, the size bound.** A `toReal` on an infinite
branch collapses to `0`, which would make the bound vacuous rather than informative; that is
`MATH-P15a-uniqueness-assembly`'s Blocker 1, and it is not re-created here.

**The order budget.** Everything runs at derivative order `n ≤ K`, and no order beyond `n` is
used — neither by the two multipliers nor by the periodicity bookkeeping, both sharpened for
exactly this reason. At the class floors that is `n = physClassFloorK d = 5d + 6`, which is also
the weight order the size fields need.

## Interval and regime

Every `d`, `K`, `L`, `n ≤ K`, real `σ ≤ n`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`; `u` in the
class and fibrewise `2π`-periodic in position.

## Downstream users

`LandauDamping/Physical/ClassFieldSize.lean`.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
