---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/NamingShift.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.NamingShift
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - epsilon-limit
  - velocity-moments
  - scattering
---

# The velocity-moment naming identity at the epsilon limit, at a shifted base index

## Main theorems

- `EpsilonLimitSetup.iteratedCoordDerivX_limitMomentRep` — **the two-index naming identity `∂_η^β â_α = i^{|β|} â_{α+β}` for the epsilon-limit family**, on the retained range `|α| + |β| ≤ m`, whenever `d < 2q` and `m + 1 + q ≤ ⌊P.m⌋`.

## Mathematical role

`HkmClass/Naming.lean` proves the naming identity read off the **zeroth** limiting moment. Every
two-index consumer in this tree reads it off a *shifted* base index instead: `Limit.trace_shift_le`
(`Limit/Damping.lean`) applies the Sobolev sup-embedding to the current `v_j f`, i.e. at
`α = e_j`, and the embedding reads `η`-derivatives — so what it needs is
`∂_η^β (v^α f)^ = i^{|β|}(v^{α+β} f)^`, which is the shape `Limit.ScatteringData.hvelAll` carries.

This module supplies that shape at the limit. It is verbatim what
`_formalization/deferrals.yaml#MATH-R6-scatteringdata-unconstructed` names under *"what would close
this"*: *"a finite, TRUNCATED moment-naming identity for `limitCoeffRep`'s retained hierarchy (at
some finite order) — not the untruncated `IsVelocityMomentFamily`/`hvelAll` every existing consumer
asks for."* Read at the reduced parameter bundle `Limit.momentOrderParameters P m hm`, whose
retained range is literally `m` (`Limit.floor_momentOrderParameters_m`), the conclusion is
*literally* `ScatteringData.hvelAll`'s statement rather than a near-miss at a different index set.

## Why it is not `Limit.isVelocityMomentFamilyOn_shift`

`HkmClass/Shift.lean`'s shift lemma routes through `Limit.iteratedCoordDerivX_moment`, whose
`hareg` hypothesis is `ContDiff ℝ ∞` of the zeroth fibre. The `ε`-limit fibre is **never** `C^∞` —
its `η`-derivatives are the limiting moments and the retained range is finite by design
(`HkmClass/Fold.lean`'s opening paragraph, and `HkmClass/ClassOrder.lean`'s first residual). The
shift is therefore redone here through `Limit.iteratedCoordDerivX_of_step`, applied to the shifted
family `γ ↦ â_{α+γ}`, whose zeroth member is `â_α` and whose one-step equations are
`EpsilonLimitSetup.coordDerivX_limitMomentRep` at the shifted base index. No smoothness beyond
first differentiability at each order used, and no Clairaut.

## The budget

One budget serves everything, and it is `Naming.lean`'s own: `m + 1 + q ≤ ⌊P.m⌋` with `d < 2q`. The
shift spends nothing extra — the family `γ ↦ â_{α+γ}` is differentiable and steps wherever
`|α| + |γ| ≤ m`, which is exactly what `|α| + |β| ≤ m` buys.

## What is deliberately absent

A `Limit.ScatteringData` instance at the limit. This module removes **one** of that bundle's seven
independent obstructions — the one the register names — and no more. The other six are itemized on
`MATH-R6-scatteringdata-unconstructed` and on `Limit/ScatteringData.lean`'s module page; the
decisive ones are `duhamelIncrement` (flag F5, which the source states it does not prove),
`hcurrent` and `hdtTrace` -- **both of which were CLOSED on 2026-09-06** by
`HkmClass/ContinuityEquation.lean`, which derives them at the `ε` limit from the chain rule alone
(no velocity integral and no `MATH-P10-shear-momentderiv`), `hcurrent` with its sign corrected to
`+i` (`MATH-R10-continuity-sign-convention`) -- and the fact that `ScatteringData.f` is a family on all of
`[0,∞)` while the `ε` limit is horizon-by-horizon with no cross-horizon pointwise representative
(`MATH-P15E-global-pointwise-representative`).

## Interval and regime

Every horizon time `t ∈ [0,T]`, every lattice mode, every velocity frequency. Both side conditions
are conditions on the **parameters**, not on the solution.

## Downstream users

None yet. It is the enabling half of `MATH-R6-scatteringdata-unconstructed`; the consumer it is
built for is a future `ScatteringData` construction at the limit.
