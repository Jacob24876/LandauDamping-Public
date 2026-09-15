---
module_path: LandauDamping/Limit/Forcing/QuadRhs.lean
import_path: LandauDamping.Limit.Forcing.QuadRhs
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p09-energy-bootstrap-improvement
alignment:
  - label: eq:P09-E
    declaration: re_pairing_regProfileRhs_le_forcingGQ
    status: partial
    divergence: "Not the label's energy inequality, which is
      `Limit.energy_inequality_of_solution`; this is only that theorem's FORCING SLOT `hG`,
      discharged at `G := Limit.forcingGQ`. Stated on the coefficient carrier, at an arbitrary
      moment family and equilibrium family rather than at a `Limit.RegProfileSolution` (strictly
      more general), and under two `Limit.PairingSplit` clauses -- fibrewise integrability and
      mode-series summability of each of the two summands -- which the source's standing `L^2`
      hypotheses supply without stating and without which `Limit.coeffPairing` is Mathlib's junk
      value `0`."
tags:
  - landau-damping
  - p22
  - p09
  - forcing
  - energy-identity
  - coefficient-carrier
---

# `LandauDamping/Limit/Forcing/QuadRhs.lean`

P22 moment-cancellation Layer D, part 2: `eq:P09-E`'s forcing slot, discharged at
`Limit.forcingGQ`.

## Main definitions

None; this module states only theorems.

## Main theorems

- `coeffPairing_neg_sub_right` — the pairing distributes over `-u - v` in its second slot, at one
  `Limit.PairingSplit` per summand.
- `gevreyMul_neg_sub` — `gevreyMul` is scalar multiplication, hence linear on that shape.
- `re_pairing_regProfileRhs_le_forcingGQ` — item D8: `Limit.energy_inequality_of_solution`'s
  `hG` slot, discharged.

## Mathematical role

`Limit.energy_inequality_of_solution` proves `(E)` at `GlobalData09`'s own **binder** `G`, under the
single slot `hG : for-all tau >= 0, Re Sum_alpha <B v^alpha f, B R_eps(tau)_alpha> <= G tau`. It was
landed in that strictly-general shape precisely so a later packet could supply `hG`. This module is
that supply, at `G := Limit.forcingGQ`.

The content is one line of algebra: `Limit.regProfileRhs` is `-regBg_alpha - regQuadMoment_alpha`
by definition and `gevreyMul` is multiplication by a scalar, so the pairing splits into
`-Lambda_alpha - N'_alpha`; summing over the truncated range and using `-x - y <= |x| + |y|`
produces `Limit.forcingGQ`, which is `|Lambda| + |N'|` by definition.

## Compatibility notes

- **`Limit.energy_inequality_of_solution` is NOT edited.** Its abstract `for-all G, hG -> (E)(G)`
  shape is what makes this discharge possible without touching it.
- **No `Limit.RegProfileSolution` is required**, though the blueprint prints one: the statement uses
  only `S.a` and `S.f0`, so it is stated at an arbitrary pair and a solution instantiates it. That
  is a strengthening, and it also keeps `Limit/Existence/SolutionOn.lean` out of this module's
  import cone.
- The two `PairingSplit` clauses are the same class of standing analytic licence as everywhere else
  in this layer; `Limit.pairingSplit_of_right_eq_zero` inhabits them at a vanishing field.

## Page status

`production`. Zero `sorry`, zero custom axioms. The one conditional statement is item D8 itself,
and its two hypotheses are inhabited.

## Downstream users

Layer F of `_formalization/p22_moment_cancellation.blueprint.md`, where `GlobalData09` is
inhabited: this is the `energy` field's forcing slot at `G := Limit.forcingGQ`, and
`Limit.forcingPreQ_of_solution` is the `forcingPre` field at the same `G`.

## Deferred tasks

None.
