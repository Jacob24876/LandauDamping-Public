---
module_path: LandauDamping/Limit/DatumRadius.lean
import_path: LandauDamping.Limit.DatumRadius
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p13-density-bootstrap-improvement
tags:
  - landau-damping
  - r11
  - admissibility
  - initial-data
  - gevrey
  - sobolev-gevrey-weight
---

# `LandauDamping/Limit/DatumRadius.lean`

R11 **Part A**: the initial-datum class is a **theorem**, not a hypothesis.

`Limit.InitialClassAt P lam' f_in` (P13's H27–H31 at a parameter Gevrey radius) is constructed
here, at any radius strictly below `lambda_1`, from the two bundles the public headline already
carries — `Limit.MomentData` and `Limit.GevData`. That is what discharges the `InitialClass`
licence recorded by `DEC-R10-fielddamping-sibling-not-headline`, and with it the last obstruction
to folding `thm:MV`'s field-damping clause into the public theorem at unchanged binders.

## Main definitions

- The datum radius and its elementary radius-chain theorems now live in the imported low-dependency
  module `Limit/DatumRadiusCore.lean`.
- `datumGap` — the radius surplus `delta = lambda_1 - lam'`, the quantity the whole file spends.
- `datumFibreConst` — the datum's weighted-fibre constant
  `G_in . (p/s/(delta/2))^{p/s} e^{-p/s}` at `p = sigma + b + 5`. It is independent of the mode
  `k` and of the velocity frequency.

## Main theorems

- The imported `datumRadius_eq`, `lam_zero_lt_datumRadius`, `datumRadius_lt_lam1`,
  `datumRadius_nonneg`, and `datumRadius_pos` supply the radius chain used here.
- `datumGap_pos`, `datumGap_datumRadius`, `gevGapAt_lam1` — the surplus is positive, is a quarter
  of `lambda_1 - lam P 0` at `datumRadius`, and is twice `Limit.gevGapAt lam' P.lam1`.
- `datumFibreConst_eq`, `datumFibreConst_nonneg` — the constant is `Limit.gevWeightedMomentConstAt`
  at the datum's order and radius pair, and it is nonnegative.
- `weighted_datum_fibre_le` — the pointwise form of item A6:
  `<k,xi>^{sigma+b+5} e^{lam' <k,xi>^{s}} ||f^in_0(k,xi)|| <= datumFibreConst P lam' G_in`,
  from `GevData.hgevin`'s envelope at `lambda_1` alone.
- `bddAbove_weighted_datum_fibre` — **item A6**, P13 H31 (`InitialClassAt.hbddin`) at the reduced
  radius.
- `integrable_weighted_datum_moment_sq` — **item A7**, P13 H29 (`InitialClassAt.hL2in`) at the
  reduced radius; the only regularity it spends is continuity of the fibre
  (`Limit.MomentData.hincontAll`).
- `s3RegX_weighted_datum_fibre` — **item A8**, P13 H28 (`InitialClassAt.hregin`) at the reduced
  radius, via `Limit.S3RegX_gevrey_of_gevBound_abstract` at the constant-in-time field
  `fun _ => f_in 0`, whose velocity moments are the datum's own family
  (`Limit.momentOf_const_of_isVelocityMomentFamily`).
- `initialClass_of_momentGev` — **item A9, the deliverable**: `Limit.InitialClassAt P lam' f_in`
  from `Limit.MomentData` and `Limit.GevData` alone, at every `lam'` with
  `lam P 0 <= lam' < lambda_1`.
- `initialClassAt_datumRadius_of_classes` — **item A15**, the same at `lam' = datumRadius P`,
  which is the instance the public assembly feeds to the field-damping route.

## Mathematical role

### Why a radius strictly below `lambda_1` is exactly what is needed

The three analytic fields of the class measure the datum against
`Psi_{sigma+b+5, lam', s}(k,xi) = <k,xi>^{sigma+b+5} e^{lam' <k,xi>^{s}}`, while
`Limit.GevData.hingev` supplies the bare Gevrey envelope
`e^{lambda_1 <k,xi>^{s}} ||f^in_alpha(k,xi)|| <= G_in` at the **full** radius. At `lam' = lambda_1`
the two exponentials cancel exactly and what is left is the bare polynomial `<k,xi>^{sigma+b+5}`,
which is unbounded — this is precisely why P13's H27–H31 could not be derived and had to be
assumed. At any `lam' < lambda_1` the surplus is spent as
`u^{p} e^{-delta u^{s}} <= (p/s/delta)^{p/s} e^{-p/s}`
(`AnalysisBase.Analysis.rpow_mul_exp_neg_rpow_le`), half of it absorbing the polynomial and half
surviving as stretched-exponential decay — which is what makes the `L^2` and `S3` clauses free as
well.

This is `main_theorem_repairs_handoff.md` R2's rule — *polynomial weights such as
`<k,eta>^{sigma+b+5}` must be paid for by a strict loss of radius at the same exponent `s`* —
applied to the last object in the tree that had not paid it.

### The radius chain

`datumRadius P = gevUpgradeRadius P 0` sits strictly between `Limit.gevWindowRadius P` and
`lambda_1`, so the datum sits above the solution window and the solution window keeps its own
room:

    lambda_1  >  datumRadius P  >  gevWindowRadius P  >  lam P 0  >=  lam P t     (t >= 0).

### Interval and regime

No time variable and no `eps`. Every `d`, including `d = 0`, where the velocity fibre is a point;
the estimate is `<k,xi> >= 1` and `sigma + b + 5 >= 0`, both dimension-free.

## Downstream users

`LandauDamping/Book/PublicAssembly/FieldDamping.lean`
(`Limit.exists_publicVlasovSolution_fieldDamping`, whose `IC` binder this file deletes).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- P13's H27–H31 are *field positions in `GlobalData13`'s signature*, not labels in the source tex,
  so the theorems here carry no `alignment:` row of their own — the same convention
  `landaudamping_limit_admissible.md` records for the class itself. The labelled statement they
  serve is P13's improvement theorem, on `landaudamping_gevrey_globalclosure_data.md`.
