---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/LimitData.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.LimitData
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - hypothesis-class
  - epsilon-limit
  - uniqueness
  - velocity-moments
---

# What the `ε`-limit family is now known to satisfy, in one statement

## Main definitions

None.

## Main theorems

- `EpsilonLimitSetup.limitMomentRep_class_data` — items (i)–(iv) of
  `MATH-R9-limit-class-membership` at the `ε`-limit family, in a single six-fold conjunction: the
  velocity-moment naming identity, conjugate symmetry of the limiting zeroth moment, the fibre
  `S3` bundle at every Sobolev weight `ρ ≥ 0`, fibrewise weighted `L²` integrability of every
  retained limiting moment, finiteness of its weighted coefficient square, and the numerical size
  bound with an explicit constant.

## Mathematical role

`MATH-R9-limit-class-membership` itemizes `Limit.HkmSolution` at the `ε` limit as five things:
(i) the naming identity, (ii) conjugate symmetry, (iii) the two `S3` bundles, (iv) the
`L²`/finiteness/size data, and (v) the per-moment equation at `α ≠ 0`. This module states (i)–(iv)
together so that the residual is readable off one signature.

No new mathematics: every conjunct is a landed theorem of `HkmClass/{Naming, MomentL2, S3Limit}`
or of `EpsilonLimit/ConjSym.lean`. What the assembly adds is the arithmetic bookkeeping — a single
budget `m + 2 + q ≤ ⌊P.m⌋` with `d < 2q` serving all four items — and the disclosure of the gap
that survives.

**The gap that closed, and the one that survives.**

1. `hareg`, `ContDiff ℝ ∞` of the limiting zeroth fibre, **was** a hypothesis of this statement and
   is gone (2026-09-06). It was never derivable — the limiting fibre's `η`-derivatives are the
   limiting moments, which exist only inside the finite moment budget — so item (a) of
   `MATH-R9-limit-class-membership` removed the demand instead, finitizing `FieldTrace.S3RegX`'s
   regularity clause to what its `L^p` clauses use. The price is two orders of budget: the single
   side condition reads `m + 2 + q ≤ ⌊P.m⌋` where it read `m + 1 + q ≤ ⌊P.m⌋`.
2. The moment range is `m`, not `⌊P.m⌋`. The Sobolev sup trace that produces the limit costs
   `q > d/2` velocity moments, so the `ε` limit is controlled on a range shorter than the class's
   own by at least `q + 3`. `Limit.UnregClass` pins its range at `⌊P.m⌋`, so these conjuncts are
   *not* literally its fields. This is item (b) and it is open.

Together with item (v) — untouched here — (b) is what stands between the constructed `ε`-limit
solution and `Limit.HkmSolution`, hence between R9's two halves and its headline.

## Interval and regime

One horizon time `t ∈ [0, T]`, every lattice mode, every velocity frequency, every Sobolev weight
order `ρ ≥ 0`; moment range `|β| ≤ m` with `m + 2 + q ≤ ⌊P.m⌋` and `d < 2q`.

## Downstream users

None yet. This is the handoff object for the packet that closes
`MATH-R9-limit-class-membership`: its conjuncts are exactly what that packet may assume, and its
two hypotheses plus item (v) are exactly what it must supply.

## Compatibility notes

- The conjugate-symmetry conjunct threads `hconj` at the regularized level, exactly as
  `Limit.EpsilonLimitSetup.limitCoeffRep_conj` does; `RegClass.hbconj` supplies it only on
  `Set.Ici 0`, so it is not discharged from the class here.
- `UnregClass.hS3` and `hS3mid` are the cases `ρ = q₀` and `ρ = p_mid` of the third conjunct, up to
  the two disclosed gaps.

## Deferred tasks

- `MATH-R9-limit-class-membership` — the three residuals: `hareg` at the limit, the moment-range
  mismatch, and item (v), the per-moment equation at `α ≠ 0`.
