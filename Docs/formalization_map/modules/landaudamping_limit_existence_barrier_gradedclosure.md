---
module_path: LandauDamping/Limit/Existence/Barrier/GradedClosure.lean
import_path: LandauDamping.Limit.Existence.Barrier.GradedClosure
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: barrierHi_zeroth
    status: partial
    divergence: "It inherits every divergence of `Limit.barrier_regProfileRhsZero` -- `q0 > d`
      (`MATH-P20-barrier-q0-threshold`), conjugate symmetry of `W-hat`, of the equilibrium and of
      the datum (`MATH-P08-Wreal`), and the datum's `L^2` size `N_in`, none of which
      `ass:P00-potential` or `Limit.MomentData` as landed supplies; and the bound is two-sided in
      time where the source states `[0, T]`. It is also only the `beta = 0` instance of the
      labelled statement: the graded orders are estimated in
      `Limit.envBound_regProfileRhs_affine` and concluded at only by blueprint items 21-23."
tags:
  - landau-damping
  - p20
  - barrier
  - graded
  - continuation
---

# `LandauDamping/Limit/Existence/Barrier/GradedClosure.lean`

P20 graded barrier, blueprint §10 items 16, 17 and 18: **the whole estimate content of the graded
layer**, at flat hypotheses. The per-order envelope of `eq:reg-profile`'s Duhamel right-hand side
stated without a `Limit.PicardSetupHi` (item 16), the order-`0` slice (item 17), and the closure at
order `n + 1` that is **affine in the order-`(n+1)` unknown** with every other slot a constant
(item 18) — which is exactly what the per-order Grönwall of the still-unwritten
`Barrier/GradedGrowth.lean` consumes.

## Main definitions

- `gradedMix` — the mixed budget family of the closure:
  `gradedMix Bhat S_ap n Y m = Bhat m` for `m <= n`, `= Bhat n + Y` at `m = n + 1`, and
  `= Bhat n + Y + S_ap m` above. The barrier below the top order, the barrier one order down plus
  the unknown **at** it, and the arbitrary a-priori constant only above it.

## Main theorems

- `envBound_regProfileRhs_of_graded` — **item 16**: `eq:reg-profile`'s right-hand side at order
  `beta`, collapsed to the total order, at flat hypotheses.
- `barrierHi_zeroth` — **item 17**: the order-`0` barrier applied to a graded solution's zeroth
  moment, and the one place the order-`0` two-norm layer enters the graded chain.
- `gradedMix_of_le`, `gradedMix_low`, `gradedMix_top`, `gradedMix_of_gt` — the four evaluation
  equations, one per branch, so that no proof below unfolds the `if`.
- `gradedMix_monotone` — the mixed family is monotone (risk R-H1's first check).
- `gradedMix_nonneg`, `gradedMix_zero_le` — nonnegative at every order, and `>= 1` at order `0` for
  **every** `n`, which is what feeds `Limit.rhsMomentEnvConst_le_of_order`'s `hone`.
- `envBound_regProfileRhs_affine` — **item 18**, the architectural crux: at `sum beta = n + 1`,

      <k,eta>^{q0} || R_eps[f0](u, momentOf w u)_beta (k,eta) ||
          <= step(n+1) . Bhat(n)  +  Top . envSupOrder q0 (n+1) (momentOf w u)

  with `step = Limit.barrierHiStep` and `Top = Limit.rhsMomentTop`. Affine in the unknown, with
  constant coefficients, and **with the a-priori constant absent from the conclusion at every
  index**.

## Mathematical role

Blueprint §10.1's finding is what this file rests on: the graded estimate never forms an energy
identity at `beta /= 0`, because `Limit.regProfileRhs`'s field factor reads the family **only
through `b 0`**. So once the order-`0` barrier is known — which is exactly what `barrierHi_zeroth`
supplies, from `Limit.barrier_regProfileRhsZero` — the order-`n` differential inequality is linear
in the unknown with constant coefficients, forced by the previous order, and the whole `L^2` half of
the order-`0` packet (`Cancellation`, `Energy`, `EnergyDeriv`, `L2Growth`, `ConjSymmetry` —
2,103 lines) is a **one-time cost at order `0`** that is not repeated here. This file uses no
`coeffPairing`, no `mixedL2Norm` beyond the one hypothesis `barrierHi_zeroth` forwards, no
`commCoeff`, and no analytic licence of `Limit.CancelLicense`.

## Compatibility notes

- **Risk R-H1's three checks, and their resolution.** The blueprint named item 18 as the highest
  risk of the graded layer precisely because three things had to hold at once and none is checked by
  a green build in isolation. All three were verified against the landed declarations *before* any
  proof in this file was written, and all three hold.
  1. **`gradedMix` is monotone.** Three seams, one hypothesis each: `Monotone Bhat` below `n`,
     `0 <= Y` from `n` to `n + 1`, `0 <= S_ap` from `n + 1` to `n + 2`, `Monotone S_ap` above.
     `0 <= Y` is free at every application, because `Y` is a `Limit.envSupOrder` and
     `Limit.envSupOrder_nonneg` needs no hypothesis at all — an unlooked-for dividend of item 12's
     `d = 0` analysis, which is what dropped that lemma's hypothesis.
  2. **The a-priori constant `S_ap` is absent at index `n + 1`**, hence absent from the conclusion.
     `gradedMix_top` is `Bhat n + Y` on the nose. This is the check that matters: the collapse's top
     slot `Sh(sum beta)` lands in the **conclusion** of `Limit.rhsMomentEnvConst_le_of_order`, so an
     `S_ap (n+1)` there would carry an arbitrary, solution-dependent constant into the barrier and
     the estimate would be a tautology.
  3. **`Limit.rhsMomentEnvConst` really reads its budget only at indices `<= beta`.** Read off the
     definitions, not the type signature: `rhsMomentEnvConst` touches `S` only through
     `Limit.regQuadMomentEnv d heps q0 T C_W S0 S R alpha`, which is
     `Limit.sepsMomentEnv d alpha (fun beta => ... dtSepsMomentEnv d T eps beta S (R beta))`; and
     `sepsMomentEnv d alpha f = sum over gamma in Finset.Iic alpha of ... * f (alpha - gamma)`
     (`MomentEnvelope.lean:146-148`) evaluates its argument only at `alpha - gamma` with
     `gamma <= alpha`, hence at multi-indices **componentwise `<= alpha`**, hence at total orders
     `<= sum_j alpha j`. The inner `dtSepsMomentEnv d T eps beta S R` is
     `dtTopConst . sepsMomentEnv d beta S + |beta| . R`, which descends once more. So at
     `sum beta = n + 1` the values above `n + 1` are never read; they exist **only** to satisfy
     `Limit.envBound_regProfileRhs`'s *globally* quantified `hb`, which is why the a-priori envelope
     may be an arbitrary sequence with no relation to the barrier.
- **The probe found no signature defect.** All eight declarations were scaffolded at `:= sorry` and
  elaborated together before a single proof was written, item 18 first, per the blueprint's own
  instruction (`run_acceleration.md` §2). Every printed statement elaborated as printed. The two
  first-run failures were file-header omissions and not statement content: `open scoped ContDiff`
  (for `ContDiff R infinity`) and `open scoped ComplexConjugate` (for `hWconj`'s `conj`).
  `scratch/sorry_inventory.md` carries the record.
- **Item 16 is a restatement, not a new estimate.** `Limit.RegIterHi.envBound_regProfileRhs_momentOf`
  (`HiParam.lean:367`) proves the same inequality at a `Limit.PicardSetupHi`. The barrier cannot
  build one: it quantifies over an arbitrary `w` carrying only the four `hbarrierHi` conjuncts, and
  a setup needs an `r`, a base time and a budget that the barrier has none of. Item 16 is that proof
  with the setup's fields spelled out — `Limit.envBound_regProfileRhs` then
  `Limit.rhsMomentEnvConst_le_of_order`, in that order and nothing else. This mirrors order `0`,
  where `Limit.regIterZero_of_duhamel` plays the same role.
- **Item 16 keeps the two budget slots separate**, the family's graded `Sh` and the zeroth moment's
  `S0`, because `Limit.regProfileRhs`'s field factor reads the family only through `b 0`. That is
  what makes the constant linear rather than quadratic in the graded unknown, and it is the whole
  reason the graded layer needs no cancellation.
- **Item 17's conclusion is about `w t`, not `momentOf w t 0`.** `Limit.momentOf_zero` identifies
  them, and the statement is written in the order-`0` shape so that
  `Limit.barrier_regProfileRhsZero` applies with no bridge. The four conjuncts are translated at
  `beta = 0` by the block already written at `ContinuationHi.lean:885-909`, cited rather than
  re-derived; the graded `exists S : N -> R` conjunct supplies order `0`'s `exists S : R` at `S 0`.
- **Two evaluation lemmas beyond the blueprint's printed list.** The blueprint prints
  `gradedMix_top` and `gradedMix_low`; `gradedMix_of_le` and `gradedMix_of_gt` are added because the
  budget hypothesis splits **three** ways and the middle branch is the only one `gradedMix_top`
  covers. `gradedMix_low` is now `gradedMix_of_le ... le_rfl`. Additions only; no statement of the
  blueprint's was weakened.
- **One `alignment:` row, `partial`.** Item 17 carries `label: prop:P00-continuation` (its
  `beta = 0` instance) and `faithfulness: weaker: ...`; the row's `divergence:` is that sentence,
  transcribed. Items 16 and 18 carry no `label:` — they are bridges of the formalization, and the
  labelled statement is the estimate that concludes at them (blueprint items 21-23, unwritten).

## Downstream users

The still-unwritten `Limit/Existence/Barrier/GradedGrowth.lean` (item 21: the per-order Grönwall
runs `envBound_regProfileRhs_affine` inside its induction step and `barrierHi_zeroth` as its base
case) and `GradedLip.lean` (item 19, which spends `envBound_regProfileRhs_of_graded` on the time
modulus). Through those, `MainHi.lean` (item 22) and `UnconditionalHi.lean` (item 23).

## Deferred tasks

- `MATH-P20-apriori-barrier` — the graded form stays open. This file is the estimate, but the
  statement `hbarrierHi` asks for is only assembled at items 21-22.
- `MATH-P20-barrier-q0-threshold` — gains a consumer here, through `barrierHi_zeroth`'s `hd`.
- `MATH-P08-Wreal` — gains a live consumer here, through `barrierHi_zeroth`'s `hWconj`,
  `hf0conj` and `hinconj`.
- `DEC-P20-graded-order0-clamp` — still owed, and still filed with the graded headline: this file
  concludes at `Limit.barrierConst`, not at the clamped `max 1 (barrierConst ...)`, so the weakened
  conclusion does not appear here either.
- `HYG-all-lean-hard-cap` — unchanged and still open. This invocation added one import line and its
  prose to `LandauDamping/All.lean`, which was already past `check_file_sizes.py`'s hard cap before
  the graded layer began; recorded, not absorbed, exactly as at `c048ab3`.
