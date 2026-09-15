---
module_path: LandauDamping/Base/SchurTestPtwise.lean
import_path: LandauDamping.Base.SchurTestPtwise
namespace: SchurTest
dependency_layer: HarmonicAnalysis
status: production
tags:
  - schur-test
  - mixed-l2
  - kernel-operator
  - ennreal
  - pointwise-estimate
  - counting-measure
---

# The Schur test at a fixed output time

## Main definitions

- `colSumPt` — the column mass `sum_k K(t,tau,k,l)` at a FIXED output time `t`, with no
  `t`-integration.
- `ColBoundPt` — the corresponding hypothesis predicate, at a fixed `t`; the bound may depend on
  `t` (in the Landau-damping application it grows like `<t>`) but not on `tau` or `l`.

## Main theorems

- `TKbarE_sq_le` — MR-B (`SchurTest.TKbar_sq_le`) at an `R>=0inf`-valued density: the per-mode
  Cauchy-Schwarz against the row mass.
- `tsum_TKbarE_sq_le` — the fixed-time Schur test
  `sum_k (TKbarE K G (t,k))^2 <= A * B_pt * int G^2 dnu`.
- `colSumPt_diagKernel`, `tsum_diagKernel_sq_le` — the `k`-diagonal specialization. For a diagonal
  kernel the pointwise column mass collapses to the scalar kernel value `N(t,tau)` itself (there
  is nothing left to integrate), so the second Schur factor is the plain sup `sup_tau N(t,tau)`
  where `SchurTest.lintegral_diagKernel_sq_le` uses the `t`-integral `int_t N(t,tau) dt`.

## Mathematical role

`SchurTest.lintegral_TKbarE_sq_le` is the `L^2`-in-time Schur test: it bounds the
TIME-INTEGRATED energy `int (TKbarE K G)^2 dnu` using the row mass and the `t`-INTEGRATED column
mass `SchurTest.ColBound`. A pointwise-in-time estimate cannot consume it — it needs the mass of
one time slice, `sum_k (TKbarE K G (t,k))^2`, and for that the second Schur factor must be the
column mass at that same fixed `t`, `colSumPt`. The two column quantities are different suprema of
the same kernel and neither implies the other; that is the whole reason this module exists.

The proof is the standard three steps, at fixed `t`: `TKbarE_sq_le` mode by mode; Tonelli
(`ENNReal.tsum_comm` and `lintegral_tsum`) to move the `k`-sum inside the `tau`-integral, where it
becomes `colSumPt`; the column bound; and the `nu`-bridge
`SchurTest.tsum_setLIntegral_eq_lintegral_nu` on `G^2`. Everything is unconditional on `[0,inf]` —
no integrability, finiteness or positivity side conditions beyond joint measurability of the
kernel and measurability of the density.

`TKbarE_sq_le` is `SchurTest.TKbar_sq_le`'s proof verbatim with `|h(q)|` replaced by `G q`: that
proof never uses finiteness of the density, only its measurability. Stating it directly here,
rather than truncating `G` and passing to the monotone limit as `lintegral_TKbarE_sq_le` does,
keeps the fixed-time statement free of the monotone-convergence bookkeeping.

## Source correspondence

This module formalizes no source statement of its own. It is the abstract half of BMM
(arXiv:1311.2870) `lem:Ptwise`'s reaction estimate (`:1843-1850`), whose two factors are a row
mass and the pointwise time response `lem:ptwiseTimeResponse`; the concrete inputs are
`Echo.exists_colBoundPt_SchC` and `Density.exists_colBoundPt_RemK`. See
`Docs/formalization_map/modules/landaudamping_limit_globaldata_ptwisedensity.md` for why BMM rows
are recorded as prose rather than an `alignment:` block
(`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`).

## Downstream users

`Limit.rhoPtSq_THL_le` (`LandauDamping/Limit/GlobalData/PtwiseReaction.lean`), which is
`thm:P12-main` at a fixed time, and — through the diagonal specialization —
`Limit.rhoPtSq_Tnl_le` (`LandauDamping/Limit/GlobalData/PtwiseTransport.lean`), which is
`thm:P11-easy` at a fixed time.

## Compatibility notes

Nothing here mentions a Landau-damping object, so this module is a **promotion candidate for
`AnalysisBase`**, exactly like `Base/SchurTest.lean` and `Base/SchurTestENN.lean`, and it is
quarantined here beside them under the Phase-4 quarantine-locally-promote-in-batches decision.
`SchurTest.lintegral_TKbarE_sq_le` and `SchurTest.ColBound` are untouched.

## Deferred tasks

None. Promotion to `AnalysisBase` travels with its two parents.
