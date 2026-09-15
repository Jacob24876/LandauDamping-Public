---
module_path: LandauDamping/Gevrey/Density/Reaction/Remainder/ColPtwise.lean
import_path: LandauDamping.Gevrey.Density.Reaction.Remainder.ColPtwise
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
tags:
  - schur-test
  - pointwise-estimate
  - landau-damping
  - r6r7
---

# The remainder kernel's pointwise-in-time column mass

## Main theorems

- `RemK_le_ptwise_majorant` — the per-mode pointwise majorant
  `RemK(t,tau,k,l) <= C (|k|/|l|) e^{-(c lam_inf/2)|k-l|^s}` on the support `0 <= tau <= t`.
- `exists_colBoundPt_RemK` — `sum_k RemK(t,tau,k,l) <= C`, uniformly in `t`, `tau` and `l`, in
  `SchurTest.ColBoundPt` shape.

## Mathematical role

Companion of `Echo.exists_colBoundPt_SchC` for the second kernel of `lem:P12-majorant`. The landed
`Density.exists_colBound_RemK` bounds the `t`-INTEGRATED column mass, which is what
`SchurTest.ColBound` means; the fixed-time Schur test `SchurTest.tsum_TKbarE_sq_le` needs the mass
of one time slice instead.

**Why there is no `<t>` here.** `RemK` differs from `Echo.Sch` in exactly the two places that
matter: it carries `1/|l|` in place of the amplitude `amp k l`, and it carries no `t - tau` factor
at all. Since the whole `<t>` of `Echo.exists_colBoundPt_Sch` came from `t - tau <= <t>`, the
remainder's pointwise column mass is bounded by an outright constant. Everything else is
identical: the time weight `<t>^b/<tau>^b` is absorbed by half the drift decay
(`Echo.exists_jbrRatio_mul_exp_le`, whose geometric input is `Echo`'s new
`jbr_le_three_mul_mixedBracket_mul_jbr`), the remaining half sums over `k` against
`1/|l| <= |k|/|l|` through the shared `Echo.tsum_ofReal_le_of_shift_majorant`, and the gain factor
`e^{-theta(lam(tau)-lam(t))<k,kt>^s}` is `<= 1` because `lam` is antitone (`antitone_lam`) and
`theta >= 0`.

Off the support (`tau < 0` or `t < tau`) the kernel is `0` by construction, so — unlike the
reaction kernel's statement — no gating hypothesis on `t` or `tau` appears at all.

## Source correspondence (prose, not an `alignment:` block)

| BMM label | line | Lean declaration | how the Lean statement differs |
| --- | --- | --- | --- |
| `lem:ptwiseTimeResponse` | 2468 | `exists_colBoundPt_RemK` | stated for this repository's remainder kernel `Density.RemK` (`lem:P12-majorant`'s second kernel, which has no counterpart in BMM's single-kernel presentation); the conclusion is a bare constant rather than `C <t>`, because `RemK` has no `t - tau` factor; existential constant |

BMM rows are recorded as prose for the reason given on
`Docs/formalization_map/modules/landaudamping_limit_globaldata_ptwisedensity.md`
(`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`).

## Downstream users

`Limit.rhoPtSq_THL_le`, the fixed-time form of `thm:P12-main`.

## Compatibility notes

`Density.exists_colBound_RemK` and `Density.exists_rowBound_RemK` are untouched. The statement is
at a generic `(s, c, theta)` rather than at `(P.s, cstar P.s, thetazero P.s)`, which is strictly
more general than the landed `exists_colBound_RemK`'s specialization and costs nothing: the proof
uses only `0 < c`, `0 < s <= 1` and `0 <= theta`.

## Deferred tasks

None.
