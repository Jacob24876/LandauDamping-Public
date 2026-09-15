---
module_path: LandauDamping/Limit/GlobalData/Solution.lean
import_path: LandauDamping.Limit.GlobalData.Solution
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:reg-profile
    declaration: regProfileSolution_of_glue
    status: partial
    divergence: "The construction itself is exact -- all seven fields of
      `Limit.RegProfileSolution` are supplied, none weakened and none replaced by a binder, at
      `a := Limit.momentOf (Limit.glue c)` and `f0 := f0` pinned rather than existentially bound.
      What it inhabits is narrower than the label in the two ways already recorded on
      `landaudamping_limit_profile_solution.md`, and both of those are inherited rather than
      introduced here -- the structure's `hvel`/`heqn` quantify over the finite
      `MultiIndex.multiIndexLeDeg d floor(P.m)` (GATE P20-B branch (B-gamma),
      `DEC-P20-moment-construction`), and its quadratic term reads as a velocity moment through
      `iteratedCoordDerivX_regQuad`, whose identification carries `GATE-E`'s term-by-term
      differentiation license at `alpha != 0` and nothing at `alpha = 0`. The hypothesis `heqn`
      consumed here is STRONGER than the field it fills -- it is asked at every real `t` and every
      multi-index -- so the truncation is a forgetting step, not an assumption."
  - label: prop:P00-continuation
    declaration: exists_regProfileSolution_globalData13_unconditional
    status: partial
    source: p00-reg-vp-gwp
    divergence: "The label's `T_eps^max = infinity` conclusion delivered AT A GENUINE
      `Limit.RegProfileSolution`, together with the datum at every velocity-moment order, the
      bi-graded a-priori bound, the smooth velocity fibres, the three `GlobalData13` clauses,
      the pointwise Gevrey envelope, (since P23 item G3) the FULL velocity-moment family at
      every time, (since P23 item G1) that same Gevrey envelope at EVERY admissible radius
      `0 <= lam' < P.lam1` rather than only at `Limit.gevUpgradeRadius P tau`, and (since P23
      item H1) the order-`0` equation at EVERY REAL `t` rather than only at `t >= 0`, and (since
      2026-09-05) CONJUGATE SYMMETRY of the order-`0` field at every real `t`, propagated from the
      datum by ODE uniqueness and not assumed
      -- with NO barrier
      hypothesis and nothing assumed about the constructed solution. Narrower than the label in exactly
      `Limit.barrier_regProfileHi`'s five disclosed ways, all inherited verbatim from
      `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional` and none
      introduced here: the pointwise weighted envelope `Limit.EnvBound` on the coefficient carrier
      in place of `X_*` (`MATH-P20-envelope-not-xlow`) with a horizon-graded constant read at
      `(Limit.glueIndex t : R) = ceil |t|` (`DEC-P20-barrier-horizon-uniform`), the two-sided time
      window where the label states `[0, T]`, `MATH-P08-Wreal`'s three conjugate-symmetry
      hypotheses plus the datum's `L^2` size, `(d : R) < q0`
      (`MATH-P20-barrier-q0-threshold`), and the order-`0` `max 1` clamp
      (`DEC-P20-graded-order0-clamp`). Additionally `Limit.GevData`'s datum half is assumed
      mode-uniform where `Limit.InitialClass.hbddin` supplies it only mode by mode, and the
      solution object inherits `Limit.RegProfileSolution`'s own truncation of the equation to
      `multiIndexLeDeg d floor(P.m)` at `t >= 0`."
tags:
  - landau-damping
  - p22
  - reg-profile
  - existence-theory
  - global-data
  - solution-concept
  - inhabitation
---

# `LandauDamping/Limit/GlobalData/Solution.lean`

P22 **Layer A**, items A2 and A3: **the first `Limit.RegProfileSolution` this repository
constructs.**

## Main theorems

- `regProfileSolution_of_glue` — item A2, the bundle match. Takes the glued global field's smooth
  velocity fibres and the graded equation and produces a `Limit.RegProfileSolution` whose moment
  family is `Limit.momentOf (Limit.glue c)` and whose equilibrium family is `f0`, both **pinned**
  in the conclusion rather than existentially bound.
- `exists_regProfileSolution_globalData13_unconditional` — item A3, the deliverable. The same
  construction run off `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_
  unconditional`, carrying **twelve** conclusions at one and the same solution: the equilibrium
  pinning, the datum at every order, the bi-graded a-priori envelope, the smooth fibres, the three
  `GlobalData13` clauses, the pointwise Gevrey envelope, the full velocity-moment naming (P23 item
  G3), the radius-free Gevrey envelope (P23 item G1), conjugate symmetry of the order-`0` field at
  every real time (clause 12, see `landaudamping_limit_globaldata_conjsym.md`) and the order-`0`
  equation at every real time
  (P23 item H1).

## Mathematical role

`Limit.RegProfileSolution` is the solution concept every P10/P11/P13 consumer of `eq:reg-profile`
is stated against — `Limit.volterra_flat_of_solution` (`Limit/Profile/Volterra.lean`) takes one, and
so does everything downstream of it. Until this module **nothing in the tree constructed one**
outside the degenerate witnesses of `Limit/AdmissibleWitness.lean`, so the roadmap's "the density
Volterra fields from `Limit.volterra_flat_of_solution`" row rested on an object with no exhibited
nondegenerate inhabitant.

The construction is a hypothesis-bundle match, and the field list was checked one by one against the
live structure rather than against a plan (`run_acceleration.md` §8.1). It matched, with one
simplification:

- `a`, `f0` — pinned, not binders.
- `hf0vel` — `Limit.MomentData.hf0vel`.
- `hf0hom` — a **bare** hypothesis rather than a whole `Limit.EquilibriumClass`. That class was the
  planned carrier, but this construction reads exactly one of its fourteen fields; taking the class
  would have imported `ass:P10a-analytic`, `eq:P10a-star` and eleven further hypotheses into a
  statement that uses none of them. `Limit.EquilibriumClass.hf0hom` supplies the bare form in one
  projection, so no caller is worse off and both theorems are strictly stronger.
- `hvel` — free: `Limit.isVelocityMomentFamily_momentOf` is unconditional (the naming equation is
  two readings of the same application of the *total* operator
  `CoordSobolev.iteratedCoordDerivX`, so no smoothness enters), then truncated by
  `Limit.isVelocityMomentFamilyOn_of_full`.
- `hmeas` — `Limit.aestronglyMeasurable_momentOf` at fibrewise measurability, which the smooth
  fibres supply through `Limit.continuous_of_contDiff_chart`. Neither smoothness nor `L^2`
  membership reaches it, because `fderiv` is measurable for every function; that is the observation
  `Limit.aestronglyMeasurable_momentOf_picardLimitZero` records with the words *"so `hmeas` is not
  an obstruction after all"*.
- `heqn` — the **graded** equation conjunct that P22 item A1 added to
  `Limit.globalData13_solution_fields_glued_of_family` and propagated through the two headlines,
  forgotten at `t < 0` and outside `multiIndexLeDeg d floor(P.m)`. The two right-hand sides are the
  same term: `Limit.regProfileRhs` is *defined* as `RegProfileSolution.heqn`'s derivative slot and
  `Limit.regProfileRhs_apply` is `rfl`.

## Nondegeneracy

`run_acceleration.md` §7's standing rule is that an inhabitation claim ships with a nondegeneracy
theorem, because the all-zero datum satisfied P08's whole 134-field bundle — twice, measured. It is
met here without a new conjunct, by the conclusion's own second clause: the solution takes the datum
`f_in` at `t = 0` at **every** velocity-moment order, and `f_in` is a binder of the theorem rather
than a choice made inside its proof. So the all-zero field satisfies this theorem only at the
all-zero datum.

## Interval and regime

All of `R` for the solution field, the datum pinning, the bi-graded envelope and the smooth fibres;
`Set.Ici (0 : R)` for the three `GlobalData13` clauses, for the Gevrey envelope, and for
`RegProfileSolution.heqn` itself, whose equation is asserted at `t >= 0` on the truncated range
`multiIndexLeDeg d floor(P.m)`. Every `d`, every `0 < eps`, every `q0` with `(d : R) < q0`, every
`W` with `C_W > 0`, `gamma >= 1` and `W-hat` conjugate-symmetric, every conjugate-symmetric
equilibrium and datum admitted by `Limit.MomentData d q0 Sf0 Sin f0 f_in` and
`Limit.GevData d P Gf0 Gin f0 f_in`.

## Compatibility notes

- **The eleventh conclusion exists because `RegProfileSolution.heqn` is one-sided, and the bundle
  therefore cannot support joint continuity in time (P23 item H1, added 2026-08-30).**
  `heqn` records `eq:reg-profile` only for `0 <= t`, and no other field of the structure constrains
  `S.a t` at `t < 0` at all: `hvel` is an algebraic identity satisfied by the zero family, `hmeas`
  is measurability, `hf0hom`/`hf0vel` are about the equilibrium. A bundle whose moment family is
  arbitrary (but bounded, and smooth in `eta`) on the negative half-line satisfies every field and
  every hypothesis P23 item H1 lists, while failing H1's conclusion — so
  `Continuous fun p : R x E => S.a p.1 0 k p.2`, which
  `Limit.volterra_integrability_of_solution` takes as its **global** `hcont` because the landed
  `hbgxi`/`hnlxi` quantify over every real time, is not derivable from `Limit.RegProfileSolution`.
  The repair is a conclusion, not a hypothesis, and it is free by the same mechanism as clause 9:
  `Limit.regProfileSolution_of_glue`'s own `heqn` argument is already global in `t`, this proof
  already binds it (`gheqn`) and used to discard everything below `t = 0`. Nothing about the
  construction changed and no hypothesis moved. `DEC-P23-regprofilesolution-heqn-one-sided` records
  the finding, the alternative that was rejected (adding an unsupplied hypothesis to
  `Limit/GlobalData/TimeReg.lean` and leaving it dangling), and why widening `heqn` in the
  structure itself was not the chosen route.
- **The graded equation had to be put on the landed surface first.** `RegProfileSolution.heqn` is
  about `Limit.momentOf`, and every landed glued conclusion stated the equation at order `0` only
  (`Limit.regProfileRhsZero` at `Limit.glue c`). P22 item A1 added the graded conjunct to
  `Limit.globalData13_solution_fields_glued_of_family` and propagated it; this module consumes it.
- **The blueprint's route for item A1 was one theorem short, and the correction is recorded on
  `landaudamping_limit_existence_barrier_unconditionalhi.md`.** It named a four-theorem chain ending
  at `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`, but that
  theorem does **not** route through `Gevrey/FieldsGlobalHi.lean`'s headline: its bridge is
  `Limit.globalData13_solution_fields_glued_of_family_gev` in `Gevrey/ClosureGlobalHi.lean`. The two
  clauses are therefore derived in `Barrier/UnconditionalHi.lean` itself, from
  `Limit.momentOf_glue_solves_of_family` and `Limit.gevBound_momentOf_glue_graded`, on the family
  that theorem already exhibits — one call each, no proof duplicated.
- **The Gevrey constant this module carries is `tau`-graded, not uniform.** It is
  `Limit.gevFamilyConst … tau …` at the covering horizon's slice of `Limit.barrierHi`, which is what
  `Limit.gevBound_momentOf_glue_graded` proves and what the three `GlobalData13` consumers spend
  (each binds its constant implicitly and is invoked at one fixed `tau`). The blueprint's printed
  signature for item A3 named a `tau`-uniform constant `gevG P Gf0 Gin`; **no such declaration
  exists**, and a `tau`-uniform Gevrey constant is not attainable from the landed machinery for the
  two independent reasons `Gevrey/FieldsGlobal.lean` records (`MATH-P20-gevrey-upgrade`, closed).
  The explicit graded constant is stated rather than existentially bound so that a later layer can
  still reason about its size.
- **`exists_regProfileSolution_globalData13_unconditional` carries an `alignment:` row under a label
  the blueprint left blank.** The blueprint assigned item A3 no `label:`. The row is added anyway,
  under `prop:P00-continuation`, because the declaration's content *is* that label composed with the
  solution concept — it is the same claim
  `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional` already carries a
  row for, restated at `Limit.RegProfileSolution` — and leaving it off would put the packet's Layer-A
  deliverable outside the fidelity record entirely.

## Downstream users

None yet. The consumers are P22's Layers C (`GlobalDataEner.hmod` through
`Limit.enerModulus_of_solution`), D (the `GlobalData09` scalars) and E
(`Limit.volterra_flat_of_solution`, which takes exactly this object).

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## P23 addendum (items G3 and G1)

A **tenth** conclusion was added 2026-08-30 at the P23 Layer G items G1/G2 landing: the graded
Gevrey envelope of conclusion 8, but at **every** radius `lam'` with `0 <= lam' < P.lam1` rather
than only at `Limit.gevUpgradeRadius P tau`. It is forwarded verbatim from
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`, whose own source
is `Limit.gevBound_momentOf_glue_graded_at` (`Gevrey/ClosureGlobalHi.lean`). **Conclusion 8 does not
imply it and it does not imply conclusion 8**: the landed radius moves with `tau`, so conclusion 8
is an envelope at a different radius at every time and no single `Limit.GevBound` covers a window,
which is exactly what `Limit.gevWindow_of_solution` needs and now gets. Adding a conjunct is a
strengthening; no hypothesis moved. `Limit/Forcing/TraceR.lean`'s `obtain` on the parent's tuple
gained one `-`.

A **ninth** conclusion was added at the P23 Layer G landing:
`forall t : R, IsVelocityMomentFamily (S.a t)`. `Limit.RegProfileSolution.hvel` is the *truncated*
`On` form; `GlobalData13.hvel` and `Limit.traceRreg_le_enerFun` both want the full one, and it is
free from the equation `S.a = momentOf (glue c)` that this proof already binds and used to discard.
Adding a conjunct to a conclusion is a strengthening: no hypothesis moved, and every reference to
this theorem elsewhere in the tree is in a docstring, so nothing downstream had to change.

The conjunct closes `DEBT-P23-globaldata13-hvel-truncated`: `GlobalData13.hvel` and
`Limit.traceRreg_le_enerFun` both want the FULL velocity-moment property and the solution exported
only `Limit.RegProfileSolution.hvel`'s truncated `On` form, so two fields were blocked on one
missing conjunct.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`Limit.volterra_flat_of_solution`'s nine integrability hypotheses are untouched.** This module
  closes the "nothing constructs a `RegProfileSolution`" half of that composition and none of the
  other half; those are P22 Layer E's (`MATH-P21-globaldata09-inhabitation` and the blueprint's
  items E3/E4).
- **`MATH-P20-barrier-q0-threshold` binds**, inherited: the hypothesis is `(d : R) < q0`, where the
  parents of the graded chain assume only `0 <= q0`.
- **`DEC-P22-layerA-gevrey-constant-graded` — filed here; resolved in part by Layer C, and CLOSED
  2026-08-30 by P23 Layer G items G1/G2 (`Limit.gevWindow_of_solution`,
  `Limit/GlobalData/GevWindow.lean`), which supplies `Limit.enerModulus_of_solution`'s `hgev`
  character for character off this theorem's tenth conclusion. Neither of the two bounds the entry
  priced was needed or exists; see the entry and
  `landaudamping_limit_globaldata_modulus.md`. The paragraphs below are the original statement of
  the problem and are kept for the record.** `Limit.enerModulus_of_solution` landed with a **window-uniform** `hgev`
  (`∀ T, ∃ λ' G, … ∀ t ∈ [0, T]`), strictly weaker than a uniform `G`, so the Gevrey conditionality
  stayed where this module put it. The entry's channel has moved to
  `landaudamping_limit_globaldata_modulus.md`, and it stays **open** on its second half only: the
  local upper bound for `Limit.gevFamilyConst … tau …` and the positive lower bound for
  `Limit.gevUpgradeRadius P tau` on a compact window are what a caller must discharge to compose the
  two theorems, and neither exists yet. The original statement of the problem follows. The eighth
  conjunct's Gevrey constant is `Limit.gevFamilyConst … tau …`, a function of `tau`, and the
  blueprint's item C2 prints `Limit.enerModulus_of_solution`'s `hgev` hypothesis at a single real
  `G`. That signature cannot be filled from this module as landed. Either C2's `hgev` becomes
  `Ghat : R -> R`, or the local boundedness of `gevFamilyConst` in `tau` on a compact window is
  proved once as a lemma; whichever is chosen goes on that entry, because taking a uniform `G` as a
  hypothesis instead would push the Gevrey conditionality back out of the constructed solution and
  into Layer C's binders.
- **`MATH-P22-regprofilesolution-provenance` is filed and closed by this landing.** It records that
  `MATH-P16-globaldata`'s "not reachable" framing predates P20/P20b, and the three corrections its
  prediction needed. `MATH-P16-globaldata` and `MATH-P21-globaldata09-inhabitation` themselves stay
  open: the solution **object** exists, the `GlobalData` bundle does not.
- **`MATH-P08-Wreal`, `MATH-P20-envelope-not-xlow`, `DEC-P20-graded-order0-clamp`,
  `DEC-P20-barrier-horizon-uniform`, `DEC-P20-moment-construction`** — all bind, all inherited,
  none introduced here.
- **`HYG-axioms-audit-hard-cap`** — the two theorems above are not in `Meta/AxiomsAudit.lean`, for
  the same reason the four `Barrier/UnconditionalHi.lean` headlines are not: that file is already
  over `check_file_sizes.py`'s hard cap and the entry's priced route is the split.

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
