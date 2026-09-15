---
module_path: LandauDamping/Echo/ColumnPointwise.lean
import_path: LandauDamping.Echo.ColumnPointwise
namespace: LandauDamping.Echo
dependency_layer: HarmonicAnalysis
status: production
tags:
  - schur-test
  - echo
  - pointwise-estimate
  - gevrey
  - lattice-sum
  - r6r7
---

# The reaction kernel's pointwise-in-time column mass (BMM `lem:ptwiseTimeResponse`)

## Main theorems

- `modeVel_eq_smul_kvec`, `modeVel_sub_eq` — `modeVel t k = t . kvec k`, and the algebraic split
  `kt - l tau = (t - tau) k + tau (k - l)` that makes the drift bracket see the time gap.
- `rmag_modeVel_sub_ge_gap` — the drift from below: `(t - tau) - tau |k-l| <= |kt - l tau|`.
- `sub_le_two_mul_max_mul_mixedBracket` — `t - tau <= 2 max(tau,1) <k-l, kt-l tau>`.
- `jbr_le_three_mul_mixedBracket_mul_jbr` — the geometric fact `<t> <= 3 <k-l, kt-l tau> <tau>`.
- `exists_jbrRatio_mul_exp_le` — the time-weight ratio `<t>^b/<tau>^b` costs only a constant when
  paired with half the drift decay.
- `Sch_le_ptwise_majorant` — the per-mode pointwise majorant
  `Sch(t,tau,k,l) <= C <t> (|k|/|l|) e^{-(c lam_inf/2)|k-l|^s}`.
- `tsum_ofReal_le_of_shift_majorant` — the `k`-summation step, shared with the remainder kernel.
- `exists_colBoundPt_Sch`, `exists_colBoundPt_SchC` — `lem:ptwiseTimeResponse`:
  `sum_k Sch(t,tau,k,l) <= C <t>`, uniformly in `tau >= 0` and `l`.

## Mathematical role

The landed column bounds `Echo.res_col_bound` and `Echo.echo_col_bound` control the
`t`-INTEGRATED column mass `sum_k int_{[0,infinity)} Sch(t,tau,k,l) dt`, which is what
`SchurTest.ColBound` means by definition and what the `L^2`-in-time Schur test consumes. BMM's
pointwise density estimate needs the OTHER column mass — at a fixed output time, with no
`t`-integration — which is their `lem:ptwiseTimeResponse` (`:2468-2484`). Neither supremum implies
the other. This module proves the second one, in `SchurTest.ColBoundPt` shape.

BMM's own proof applies the bracket sub-additivity `ineq:Comps` to the per-mode integrand at the
single time `t` and reads off `<tau> <= <t>` for the surviving polynomial factor. Here the
kernel's polynomial factors are `<t>^b/<tau>^b` (the time weight this repository carries and BMM
does not) and `t - tau`, so the argument splits the drift decay `e^{-c lam(tau) <k-l, kt-l tau>^s}`
in half:

* one half absorbs the WHOLE time-weight ratio. This is the one genuinely new step:
  `jbr_le_three_mul_mixedBracket_mul_jbr` says the drift bracket cannot stay small while `t - tau`
  is large compared with `tau`. Writing `kt - l tau = (t-tau) k + tau (k-l)`, either `|k-l|`
  already exceeds `(t-tau)/(2 max(tau,1))`, or the second term is too small to cancel the first and
  `|kt - l tau| >= (t-tau)/2`; both branches use `|k| >= 1` (`one_le_rmag_kvec`). With
  `<t> <= <tau> + (t-tau)` and `max(tau,1) <= <tau>` this gives `<t> <= 3 MB <tau>`, hence
  `<t>^b/<tau>^b <= 3^b MB^b`, and `y^b e^{-gamma y^s}` is bounded on `y >= 1`
  (`pow_mul_exp_neg_rpow_bounded`). So the time weight costs a CONSTANT, not a power of `<t>`;
* the other half survives as `e^{-(c lam_inf/2)|k-l|^s}` and, against the amplitude's `|k|/|l|`
  with `|l| >= 1`, sums over `k` to the finite `Sw_s + S_s`
  (`weighted_latMag_shift_tsum_le`).

The single power of `<t>` in the conclusion is therefore exactly the kernel's own
`t - tau <= <t>`, matching the role of the source's `<tau> <= <t>` — and it is the source of
`lem:Ptwise`'s linear-in-`t` loss.

## Source correspondence (prose, not an `alignment:` block)

| BMM label | line | Lean declaration | how the Lean statement differs |
| --- | --- | --- | --- |
| `lem:ptwiseTimeResponse` | 2468 | `exists_colBoundPt_Sch`, `exists_colBoundPt_SchC` | stated for THIS repository's reaction kernel `Echo.Sch`, whose polynomial factors are `<t>^b/<tau>^b` and `t - tau` rather than the source's `<tau>`; the constant is existential and the source's `sqrt(K_2) eps` prefactor (which comes from its bootstrap control of `f`, not from the kernel) is absent, since `Sch` is already the bootstrap-normalized kernel |

BMM rows are recorded as prose for the reason given on
`Docs/formalization_map/modules/landaudamping_limit_globaldata_ptwisedensity.md`
(`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`).

## Downstream users

`Limit.rhoPtSq_THL_le` via `SchurTest.tsum_TKbarE_sq_le`. The companion for the remainder kernel
is `Density.exists_colBoundPt_RemK`, which reuses `tsum_ofReal_le_of_shift_majorant` from here.

## Compatibility notes

`Echo.res_col_bound`, `Echo.echo_col_bound` and `Echo.exists_colBound_SchC` are untouched; this
module adds a second, independent column quantity beside them rather than replacing either.

The hypotheses are weaker than the `t`-integrated column bound's: `0 < c` and `0 < s <= 1` only.
In particular NO relation between `P.a` and `s` is needed, because this estimate never enters the
echo-region analysis — it never splits the window at all.

## Deferred tasks

None.
