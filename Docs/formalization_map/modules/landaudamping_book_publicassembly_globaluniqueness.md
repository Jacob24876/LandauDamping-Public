---
module_path: LandauDamping/Book/PublicAssembly/GlobalUniqueness.lean
import_path: LandauDamping.Book.PublicAssembly.GlobalUniqueness
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: GlobalEquationFamily.unique_against_unregClass_global
    status: partial
    divergence: "Uniqueness is an implication whose antecedent -- coefficient-level agreement of
      the two families at `t = 0` -- is `MATH-R9-limit-class-membership` and is not discharged
      here, and the comparison is drawn on the retained moment range `|alpha| <= n` with
      `d/2 < n` and `n + 2 + q <= floor m` rather than at every velocity-moment order."
tags:
  - landau-damping
  - r11
  - uniqueness
  - global-carrier
  - public-assembly
---

# `LandauDamping/Book/PublicAssembly/GlobalUniqueness.lean`

R11 **Part C**: `thm:MV`'s uniqueness clause at the **global** coefficient carrier.

## Main definitions

There are none.

## Main theorems

- `GlobalEquationFamily.unique_against_unregClass_global` — the global coefficient family agrees
  almost everywhere, at every retained velocity-moment order and at every time of `[0, m+1]`,
  with any member of the advertised global class on that horizon carrying the same equilibrium
  and the same datum at `t = 0`.

## Mathematical role

`Limit.EpsilonLimitEquationSetup.unique_against_unregClass` compares one horizon's `eps`-limit
with an arbitrary member of the advertised global class **on that horizon**. `thm:MV` asks the
comparison on `[0, infinity)`.

The transport is one rewrite. `Limit.GlobalEquationFamily.globalMomentRep` **is** every horizon's
`limitMomentRep` at every nonnegative time
(`Limit.GlobalEquationFamily.globalMomentRep_eq_horizon`), so the fixed-horizon conclusion read at
the horizon `m` is literally the global conclusion on `[0, m+1]`; quantifying `m` over the
naturals covers `[0, infinity)`, since the closed intervals `[0, m+1]` exhaust it.

The comparator's `Limit.UnregClass` membership is asked at the horizon `m + 1`, i.e. on the
interval the conclusion is drawn on. That is the source's own shape — `thm:MV` asks the
competitor to be a solution in the advertised class on `[0,T)` for every `T` — and is not a
repository narrowing.

## Interval and regime

Each integer horizon `[0, m+1]`, hence `[0, infinity)`; the retained comparison range
`|alpha| <= n` with `d < 2q`, `d/2 < n`, `n <= floor m` and `n + 2 + q <= floor m`.

## Downstream users

R11 Part C's four-clause public theorem.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The clause remains an **implication**: its antecedent is `MATH-R9-limit-class-membership`,
  exactly as in the landed `Limit.thm_MV_public`. Nothing about that changes here.
