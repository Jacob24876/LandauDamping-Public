---
module_path: LandauDamping/Physical/ClassPositionDeriv.lean
import_path: LandauDamping.Physical.ClassPositionDeriv
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - sobolev
  - velocity-moments
  - uniqueness
  - physical-side
---

# Pure position derivatives of a class member

## Main theorems

- `iteratedPositionDeriv_const_mul` — **a pure position derivative commutes with a velocity-only
  factor**, with no Leibniz remainder. This is the whole reason the position direction is the
  affordable one.
- `velMonomial_add_single`, `sum_add_pi_single` — the monomial identity `v^{β + s e_j} = v_j^s·v^β`
  and the degree of `β + s e_j`.
- `memLp_iteratedPositionDeriv_physMoment` — the `L²` transfer: a pure position derivative of a
  moment is in `L²`, dominated pointwise by the class's own `iteratedFDeriv`
  (`Limit.norm_iteratedPositionDeriv_le`) and jointly continuous
  (`Limit.continuous_iteratedPositionDeriv`).
- `integrable_iteratedPositionDeriv_physMoment` — the `L¹` transfer, by the same Cauchy–Schwarz
  against `⟨v⟩^{-(L-|β|)}` that `Limit.integrable_physMoment_of_memPhysHkEll` spends at derivative
  order `0`, with the weight commuted **inside** the derivative so that each of the `d + 1`
  dominating moments has degree exactly `L`.

## Mathematical role

`Limit.MemPhysHkEll K L u` controls derivatives **of moments** — the velocity weight innermost.
The coefficient layer's multipliers are stated at pure one-directional derivatives. This module
converts one into the other in the position direction.

**Why position only.** `∂_v^m(v^γ u)` expands with binomial remainders, so the corresponding `L²`
transfer in the velocity direction needs a commutator expansion this module deliberately does not
attempt. The position half is what the lattice envelope needs — decay in the mode `k`, uniformly in
the velocity frequency — and that is what the competitor's electric field and its `ℓ¹` bound run
on. The velocity half is owed by the size fields `hL2`/`hfin`/`hbound` of `Limit.UnregClassOn` and
is recorded as outstanding in `MATH-R10-velocity-moment-commutator`.

## Interval and regime

Every `d`, `K`, `L`; derivative order `m ≤ K`, moment `β` with `|β| ≤ L` and the slack
`d < 2(L − |β|)`. Nothing here mentions the Vlasov equation, a field, or a time variable.

## Downstream users

`LandauDamping/Physical/LatticeEnvelope.lean`, and through it the competitor's field.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- `MATH-R10-velocity-moment-commutator` — the velocity-direction twin of
  `integrable_iteratedPositionDeriv_physMoment`, which needs the Leibniz expansion of
  `∂_v^m(v^γ u)`.
