---
module_path: LandauDamping/Limit/Existence/Gevrey/FieldsGlobal.lean
import_path: LandauDamping.Limit.Existence.Gevrey.FieldsGlobal
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: globalData13_solution_fields_glued_of_gevBound
    status: partial
    divergence: "Inherits `Limit.globalData13_solution_fields_glued`'s own disclosed divergence --
      the `Set.Ici 0` form carries the barrier and exhausting-family hypotheses of
      `Limit.exists_global_regProfileRhsZeroSolution` and the graded regularity of the family --
      with the Gevrey hypothesis weakened from a mode-, order- and time-uniform envelope at radius
      `Pp.lam1` to a time-graded envelope at the radius the conclusion consumes,
      `Limit.gevUpgradeRadius Pp tau`."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - gevrey
  - s3reg
  - global-data
  - continuation
---

# `LandauDamping/Limit/Existence/Gevrey/FieldsGlobal.lean`

P20b **Layer G4c** — `GlobalData13`'s three solution-side fields on **all** of `Set.Ici 0`, at the
glued global solution. Blueprint item 56, **GATE P20b-F branch (F-iii)**, landed once
`DEC-P20a-partC-checkpoint` closed on P20a Part C.

**Re-statused `production` → `partial`, 2026-08-28**, per the audit of
`_formalization/p20b_graded_exhausting_family.blueprint.md` (judgement call 2) and
`DEC-P20b-fieldsglobal-page-status`: `globalData13_solution_fields_glued` takes `hgradgev` (a
per-order Gevrey envelope of the exhausting family) as an argument, and neither this repository nor
`AnalysisBase` proves it for any concrete instance — the sharpened `check_page_status.py` criterion
("does the repo contain a proof of the hypothesis for a concrete instance?") answers no, and the
source discharges this regularity rather than assuming it, so the "the source also assumes it" carve-
out does not apply. This page previously read `production` with zero `alignment:` rows, which put it
outside `check_page_status.py`'s `offenders()` reach (that gate only examines `production` pages
carrying at least one `partial` row) — a genuine blind spot, not a considered verdict. No `.lean` file
changed; only this page's status.

## Main theorems

- `momentOf_congr_time` — two fields that agree at one time have the same moment family at that
  time, with no hypothesis: `Limit.momentOf c t alpha` is a coordinate derivative of `c t` and
  nothing else.
- `momentOf_glue` — the glued field's moments at `t` are the covering member's moments at `t`.
  `Limit.glue_apply` is a definitional equality, so **no coherence hypothesis is needed** for this;
  coherence is what makes the choice of member irrelevant, and only the solution clauses need that.
- `globalData13_solution_fields_glued_of_gevBound` — **Tier-3 item T3-7**: the same conclusion at
  the Gevrey hypothesis the proof actually spends — a **time-graded** constant `Ghat : R -> R` at
  radius `Limit.gevUpgradeRadius Pp tau`, on the glued field — rather than one constant uniform in
  horizon, time and order at the full radius `Pp.lam1`. Added 2026-08-28 under GATE T3-A branch
  (A) (additive); this is the form `Limit.gevBound_momentOf_glue` (`Gevrey/ClosureGlobal.lean`)
  discharges unconditionally.
- `globalData13_solution_fields_glued` — **blueprint item 56, branch (F-iii)**: at the glued field
  `Limit.glue c`, the landed global headline's four solution clauses **and** `GlobalData13.hreg`,
  `hL2`, `hfinA` at every `tau >= 0`, under two graded hypotheses on the exhausting family.
  **Statement, name and hypotheses unchanged by the Tier-3 landing**; only its proof body changed,
  and only to become the six lines it already contained applied to the theorem above.

## Mathematical role

Branch (F-i) (`Gevrey/Fields.lean`, `Limit.globalData13_solution_fields`) is unconditional and
local: the three clauses on `Set.Icc 0 T'`, for the constructed solution read at the window's
nearest point. This module states them on the time set `GlobalData13` actually quantifies over,
`Set.Ici (0 : R)`, for a field that genuinely solves `eq:reg-profile` at `alpha = 0` at every real
time — and pays for that with two hypotheses it does not discharge.

**The two graded hypotheses.**

- `hgradsm` — every family member has `C^infinity` velocity fibres on its own horizon `[-n, n]`.
- `hgradgev` — every family member's velocity moments of order at most `floor Pp.m` carry **one**
  Gevrey envelope `Ghat` at radius `Pp.lam1`, uniformly on `[-n, n]`.

Both are order-`beta` statements about an order-`0` construction, so neither follows from what P20a
Part C landed. Discharging them is a **graded continuation** — P20a Part C at every order — and the
naive shape (one graded `PicardSetupHi` covering `[-n, n]`) is unsatisfiable, because
`Limit.exists_picardSetupHi` returns `r <= 1`; that is
`Limit.picardSetup_all_horizons_degenerate`'s failure mode one level up, and it is why this branch
hypothesizes rather than constructs. Register entry `MATH-P20-gevrey-upgrade` owns the residual.

**Why the transport is cheap, and why that is not a shortcut.** `Limit.momentOf c t` depends on `c`
only through the single field value `c t`, and `Limit.glue c t = c ceil(|t|) t` definitionally. So
`momentOf_glue` moves every fibre-level property from the covering family member to the glued field
at each fixed time, with no uniqueness or uniformity argument. The work is not in the transport; it
is in items 53–55 being available at a **free** field at all, which is the abstraction retrofitted
into `Gevrey/Fields.lean` and `Gevrey/Weighted.lean` in the same pass.

## Deviation from GATE P20b-F(F-iii) as filed: `hgradenv` is not taken

The gate's sketch listed **three** graded hypotheses; this module takes **two**. The third,
`hgradenv` (a per-order polynomial `EnvBound`), is unused: the polynomial envelope enters the
concrete chain only through blueprint item 50, whose output is the Gevrey envelope, and `hgradgev`
supplies that directly. Taking it would have strengthened the hypotheses for no conclusion, so it is
dropped. This makes the landed theorem **stronger** than the gate's sketch, not weaker; the
deviation is recorded on `DEC-P20b-gevrey-fieldset`.

## Interval and regime

The four solution clauses hold on **all of `R`**; the three `GlobalData13` clauses on
`Set.Ici (0 : R)`, where `0 <= tau` is what `LandauDamping.lam_lt_lam1` needs. Every `d`, every
`0 < eps`, every `0 <= q0`, every `W` and equilibrium admitted by `hstep` (inhabited by
`Limit.exists_stepFamily`); the truncated multi-index range `multiIndexLeDeg d floor(Pp.m)`; the
weight is `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s`, matching `GlobalData13` exactly.

## Compatibility notes

- **P13's H34–H36 are field positions in `GlobalData13`'s Lean signature, not labels in the source
  tex.** Blueprint item 56 cites them as `label:` values; resolved against
  `IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, no such labels exist. The precedent is
  recorded on `landaudamping_limit_admissible.md` (H27–H31) and on
  `landaudamping_limit_existence_gevrey_fields.md`. **No `alignment:` row is owed for H34–H36**,
  for the same reason none is owed there; the one real row for that material,
  `label: sec:P14-conv` on `declaration: GlobalData`, lives on
  `landaudamping_gevrey_globalclosure_data.md`. The single row this page does carry is a different
  citation: `prop:P00-continuation`, the continuation statement `globalData13_solution_fields_
  glued_of_gevBound` delivers at the glued global field, which is a real label in
  `IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex` and is the label
  `landaudamping_limit_existence_gevrey_fieldsglobalhi.md` already cites for the same material.
  It is filed against the Tier-3 declaration only; `globalData13_solution_fields_glued` carried no
  row before this packet and carries none after it.
- **`GlobalData13` is not constructed here.** These are the three fields' *propositions* in the
  structure's own spelling, at the glued family — not a `GlobalData13` term.
- **This theorem is conditional, and says so in its own docstring.** The two graded hypotheses are
  real assumptions; the statement is not weaker for carrying them, it simply says less than an
  unconditional one would. Branch (F-i) remains the unconditional deliverable.
- **`MATH-P20-gevrey-upgrade` is restated a second time, not closed.** Its trigger asks for the
  three fields on `Set.Ici 0` from a constructed solution; the *field* is now constructed (P20a
  Part C) and the *time set* is now reached, but the family's graded regularity and Gevrey bounds
  are hypothesized. The residual is exactly those two hypotheses.
  **Superseded 2026-08-28 by the Tier-3 landing**: the entry is now closed, and what closed it is
  `globalData13_solution_fields_glued_of_gevBound` plus `Limit.gevBound_momentOf_glue`, **not** a
  proof of `hgradgev`. See the next bullet.
- **`hgradgev` as literally written is still not proved, and cannot be.** It asks for one constant
  uniform in `n`, `t` and `alpha` at the FULL radius `Pp.lam1`. Both strengthenings are
  unattainable from the landed machinery: `Limit.gevGradConst Pp.s Pp.lam1 lam' ...` is
  division-by-zero junk at `lam' = Pp.lam1` (a `Limit.GevBound` has no polynomial order to spend
  on `Limit.gradVCoeff`'s degree-one factor `eta_j`, so it pays with radius —
  `DEC-P20b-gevrey-gradient-radius`), and the landed estimate is `G_in + |t - t0| . C_gev(T, alpha)`,
  affine in the elapsed time with `C_gev` growing in the absolute horizon. What Tier 3 supplies is
  the **time-graded envelope at `Limit.gevUpgradeRadius Pp tau`** that branch (F-iii)'s own proof
  consumes, and the two are interchangeable at every consumer because
  `Limit.S3RegX_gevrey_of_gevBound`, `Limit.integrable_gevrey_of_gevBound` and
  `Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` each bind `{Ghat : R}` implicitly and are each
  invoked at one fixed `tau`. Anyone writing "`hgradgev` is now proved" would be writing something
  false.
- **Page status re-checked 2026-08-28 at the Tier-3 landing, and deliberately left `partial`.**
  `DEC-P20b-fieldsglobal-page-status` closed on 2026-08-28 with the demotion below, and its own
  criterion — does the repo prove the hypothesis for a concrete instance? — still answers **no** for
  `globalData13_solution_fields_glued`'s `hgradgev`, since Tier 3 proves the weaker consumed form
  rather than that proposition. The new `globalData13_solution_fields_glued_of_gevBound` does pass
  the criterion (`Limit.gevBound_momentOf_glue` is the concrete instance), but a page's status is
  the weakest of its theorems, so the page stays `partial`.

## Downstream users

`Limit/Existence/Gevrey/FieldsGlobalHi.lean` (P20b Layer G4d, landed 2026-08-28) — the wiring step
that supplies eight of `globalData13_solution_fields_glued`'s nine hypotheses from
`Limit/Existence/ContinuationHi.lean`'s constructed graded exhausting family, leaving `hgradgev`.

`Limit/Existence/Gevrey/ClosureGlobalHi.lean` (P20b Tier 3, File 2, landed 2026-08-28) — consumes
`globalData13_solution_fields_glued_of_gevBound` instead, supplying its `hgev` from
`Limit.gevBound_momentOf_glue`, so that the resulting headline
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev` carries **no** Gevrey hypothesis
on the constructed solution.

Beyond those, the consumer is whichever packet assembles a `GlobalData13`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Nothing is discharged *in this module***, deliberately: this file states branch (F-iii) at
  hypotheses and its siblings supply them. `Gevrey/FieldsGlobalHi.lean` discharges `hgradsm` (and
  the seven order-`0` hypotheses) for the constructed family, and `Gevrey/ClosureGlobalHi.lean`
  discharges the Gevrey clause of `globalData13_solution_fields_glued_of_gevBound` off
  `Gevrey/ClosureGlobal.lean`. `globalData13_solution_fields_glued`'s literal `hgradgev` remains
  unproved and is not expected to be provable — see the compatibility note above.
- **Branch (F-ii) of GATE P20b-F is not written anywhere** — refused at the gate. See
  `DEC-P20b-gevrey-fieldset`.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

Every Gevrey exponent this module used to state at `P.sstar` is now `P.s`, the exponent
`cleanLD.tex` `thm:MV` measures the datum at and states scattering at. The change is a **retype,
not a re-derivation**: the proofs here spend only `0 < exponent` (`LandauDamping.s_pos`) and
`exponent <= 1` (`LandauDamping.s_le_one`), both of which `P.s` satisfies, and no step compares the
two exponents. The equilibrium's own envelope stays at `P.sstar` -- that exponent is the source's
(`ass:P07-f0`) -- and enters the `P.s`-typed chain through `Limit.GevBound.mono_exponent_down`,
which lowers a Gevrey exponent at the same radius and the same constant because `1 <= <k,eta>`.

No statement weakened: at a fixed radius the `P.s` weight is pointwise SMALLER than the `P.sstar`
one, so a `P.s` envelope on a datum is a weaker hypothesis and a `P.s` bound on a constructed
object is a weaker conclusion -- but the datum-side hypotheses and the carrier-side conclusions
move together, and the headline that consumes them is stated at the source's exponent throughout.
