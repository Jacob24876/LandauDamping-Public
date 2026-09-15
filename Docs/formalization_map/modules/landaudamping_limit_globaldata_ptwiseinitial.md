---
module_path: LandauDamping/Limit/GlobalData/PtwiseInitial.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseInitial
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - density
  - pointwise-estimate
  - gevrey
  - constants
  - r6r7
---

# The initial-data term, pointwise in time (BMM `ineq:rhoPtID`, item 2)

## Main definitions

- `CinPtAt`, `CinPt` — the pointwise initial constant `2^((sigma+b+5)/2) Gamma_* C_sup` at a
  general Gevrey datum radius, and its value at the source's own `lambda_1`.

## Main theorems

- `CinPtAt_pos`, `CinPt_pos` — the two positivity lemmas of those constants, under `d < 2q`.
- `CinPtAt_le_CinPt` — monotonicity in the Gevrey datum radius: `Gamma_*` and `C_sup` are
  nondecreasing in it, so the reduced-radius estimate implies the landed one.
- `rhoPtSq_Hin_le` — the initial-data term at a fixed time: `rhoPtSq P H^in t <= (C^pt_in eps0)^2`
  for every `t >= 0`, with no `<t>` loss.

## Mathematical role

Layer 2 of the R11 split of `Limit/GlobalData/PtwiseDensity.lean`. This is
`Density.Nb_Hin_le`'s own pointwise heart: the same two steps — the `H^{d/2+}` embedding into
`C^0` summed over modes (`FieldTrace.tsum_fiber_sup_le`, which is
`FieldTrace.sobolev_sup_embedding` summed over `k`), and the "`lambda(t)` is decreasing" step
(`Density.jbr_rpow_mul_streamSymbolA_le_sharp_time`) — stopping before the time integral. The
constant is therefore `Density.Cin` divided by `sqrt(pi/2)`, the `sqrt(int_0^infinity <t>^{-10})`
that only the `L^2`-in-time statement pays.

`hHin` is a naming hypothesis, exactly as in `Density.Nb_Hin_le`, so the statement does not depend
on whether the regularizer `m` is `sigma_eps` or `Pi_eps`.

R11 Part A widened both `rhoPtSq_Hin_le` and the assembly to a general datum radius
`lam P 0 <= lam' <= P.lam1`, reading every datum hypothesis at `lam'`. **The conclusions did not
move**: `CinPt d q P` is now the abbreviation `CinPtAt d q P P.lam1`, and `CinPtAt_le_CinPt`
returns the reduced-radius estimate to it. The one real proof edit is the `hbudget` bridge from
the `lambda_1`-typed `SmallData` budget, by `weightedCoeffSq_mono_weight` against
`sobolevGevreyWeight_mono_lam`.

## Interval and regime

Every `t >= 0` — no upper endpoint and no `t`-loss. Needs `d < 2 floor(P.m)` (the Sobolev
embedding), `0 < eps <= 1` (the heat regularizer), and `lam P 0 <= lam' <= P.lam1`.

## Source correspondence

BMM, *Landau damping: paraproducts and Gevrey regularity*, arXiv:1311.2870, `ineq:rhoPtID`
(`:1815-1819`); this project's `eq:P11-Cin` for the constant. The Lean statement is at the
REGULARIZED source term `H^in_eps` (a `Theta_eps` heat average against a bounded symbol) and at
the `<t>^b`-weighted streaming symbol, with the explicit constant `CinPt` in place of the source's
`<~`. The full source table, and the reason it is recorded as prose rather than as an
`alignment:` block (`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`), live on
`landaudamping_limit_globaldata_ptwisedensity.md`.

## Downstream users

`Limit.ptwise_density_bound` (`PtwiseDensity.lean`), and through it
`Limit.exists_ptwise_density_bound_of_globalData` (`PtwiseInstance.lean`) and
`Limit.ptwise_density_and_field_bound_of_classes` (`PtwiseHeadline.lean`).

## Compatibility notes

Pure relocation from `PtwiseDensity.lean` at R11: no declaration renamed, no statement changed,
no proof step altered. `LandauDamping/All.lean` imports this module explicitly, and every former
importer of `PtwiseDensity` still sees these six declarations through that module's imports.

## R12 Packet B radius migration (2026-09-13)

The initial pointwise estimate separates the profile radius lam' from the smallness radius mu: it assumes lam P 0 <= lam' <= mu <= P.lam1 and consumes SmallDataAt P mu, while preserving CinPt.
