---
module_path: LandauDamping/Limit/Existence/Gevrey/FieldsGlobalHi.lean
import_path: LandauDamping.Limit.Existence.Gevrey.FieldsGlobalHi
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: exists_globalData13_solution_fields_glued_of_barrierHi
    status: partial
    divergence: "The label's `T_eps^max = infinity` conclusion, in the pointwise weighted envelope
      on the coefficient carrier rather than in `X_*`, with the label's a-priori bound taken as a
      hypothesis (`hbarrierHi`, the BI-graded restatement of `MATH-P20-apriori-barrier`: a barrier
      `B : R -> N -> R` read at the horizon and at the total velocity-moment order, monotone in
      each slot, on graded Duhamel-from-`0` solutions with smooth velocity fibres, an
      interval-integrable graded right-hand side and some a-priori graded envelope on the window)
      rather than proved. Beyond that carrier and that
      hypothesis the continuation half is unnarrowed -- the exhausting family is constructed, not
      assumed, and the moment index is neither fixed at `alpha = 0` nor truncated. The
      `GlobalData13` clauses appended to it are delivered only under the further hypothesis
      `hgradgev` (one Gevrey envelope on the constructed family's moments of order at most
      `floor Pp.m`), which nothing landed discharges
      (`MATH-P20-gevrey-upgrade`); that hypothesis therefore sits inside the existential, as an
      antecedent, rather than as a binder of the theorem.
      **STRENGTHENED 2026-08-29 (P22 item A1).** Two conjuncts were added to the consequent and no
      hypothesis moved: the GRADED equation `HasDerivAt (fun s => momentOf (glue c) s beta k eta)
      (regProfileRhs eps W f0 t (momentOf (glue c) t) beta k eta) t` at every real time and every
      multi-index (the glued block's fifth clause), and the pointwise Gevrey envelope at radius
      `Limit.gevUpgradeRadius Pp tau` at the same `Ghat` the antecedent supplies (the conclusion's
      last clause). Both were already computed inside the bridge's own proof and discarded; a
      conjunct added to a conclusion is a strengthening, so nothing on this row is weakened by
      them."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - gevrey
  - global-data
  - continuation
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/Gevrey/FieldsGlobalHi.lean`

P20b **Layer G4d** — the wiring step that composes GATE P20b-F branch (F-iii)
(`Gevrey/FieldsGlobal.lean`) with the **graded exhausting family** of
`Limit/Existence/ContinuationHi.lean`. Not a blueprint item: this module states no new mathematics,
it discharges eight of branch (F-iii)'s nine hypotheses by construction.

## Main theorems

- `momentOf_glue_solves_of_family` — the graded solution half, factored out: it discharges
  `Limit.momentOf_glue_solves`'s order-`0` coherence hypothesis from the family's own six conjuncts
  (the all-radii step family plus `Limit.glue_coherent_of_unique_graded`, because under the
  horizon-graded barrier the datum radius `B n 0` moves with `n`) and hands back the glued datum at
  every order, the bi-graded envelope at the covering horizon, the smooth fibres and the **graded**
  equation. A declaration rather than a `have` because the graded equation has a second consumer on
  a different import path — see the note below.
- `globalData13_solution_fields_glued_of_family` — the bridge. Takes the six conjuncts of
  `Limit.exists_family_regProfileHiSolution`'s conclusion as flat hypotheses about a given family
  `c`, plus `hgradgev`, the standing data `Limit.MomentData` and the barrier's horizon monotonicity
  `hBhorizon`, and delivers branch (F-iii)'s conclusion at `Limit.glue c` — with the order-`0`
  envelope clause read at `B (glueIndex t) 0`. Nothing in it is existential, so it is the reusable
  half.
- `exists_globalData13_solution_fields_glued_of_barrierHi` — the headline. Its hypotheses are
  exactly those of `Limit.exists_global_regProfileHiSolution_of_barrier` (`heps`, `hq0`, `hCW`,
  `hgam`, `hW`, `D`, `hBorder`, `hBhorizon`, `hSinB`, `hbarrierHi`); it exhibits the constructed
  family, states the six facts that make it a genuine graded Duhamel-from-`0` solution family, and
  then asserts `hgradgev -> (F-iii)'s conclusion` at every `Pp` and every `Ghat`.

## The barrier is bi-graded (regraded 2026-08-28)

GATE P20-A branch (A-i) and GATE P20-C branch (C-i), executed for
`Limit/Existence/{ExtendHi,ContinuationHi}.lean` on 2026-08-28 and consumed here in the same day's
follow-up that closed `DEC-P20-gevrey-chain-red-build`. Three things moved, all inherited:

- `B : R -> N -> R`, monotone in the horizon (`hBhorizon`) and in the order (`hBorder`). The landed
  shape graded by the order alone asserted one envelope ball valid on every finite window at once,
  which is strictly stronger than `prop:P00-continuation`, whose constant grows with the horizon.
- the datum's budget `Sin : N -> R` is a **separate object** from the barrier, bridged by `hSinB`.
  Every landed call site had passed the barrier itself into `Limit.MomentData`'s budget slot.
- `hbarrierHi`'s quantified `w` carries smooth velocity fibres and interval-integrability of the
  graded right-hand side ahead of the Duhamel identity.

**What that does to this module's own conclusions.** Both theorems' order-`0` envelope clause moves
from `EnvBound q0 (B 0) (glue c t)` — one constant for all time — to
`EnvBound q0 (B (glueIndex t) 0) (glue c t)`, the barrier at the least integer horizon covering `t`.
That is a genuine change in what is concluded, and it is the point of the gate: the horizon-uniform
form asserted a global-in-time invariant ball the source does not claim. No other clause moves.
See `DEC-P20-barrier-horizon-uniform`, `DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-gevrey-chain-red-build`.

## A fourth conjunct on `hbarrierHi` (mirrored 2026-08-29), and it moves nothing

GATE P20-C branch (C-i'), graded form, executed for `Limit/Existence/{ExtendHi,ContinuationHi}.lean`
earlier the same day and mirrored here. `hbarrierHi`'s quantified `w` now additionally carries an
a-priori graded envelope on the window --
`exists S : N -> R, forall t in [-sigma, sigma], forall beta, EnvBound q0 (S (sum beta))
(momentOf w t beta)` -- with `S` existentially bound and **absent from the barrier's conclusion**.
It is the graded transcription of the source's standing `f_eps in C([0,T]; X_*)`, and it is
inherited verbatim from `Limit.exists_global_regProfileHiSolution_of_barrier`; nothing about it
originates here.

**Unlike the 2026-08-28 regrading, this one changed no proof line and moved no conclusion.** This
module applies `hbarrierHi` **zero** times -- both theorems forward it verbatim into
`Limit.exists_family_regProfileHiSolution` -- so mirroring the conjunct was a pure signature edit,
verified by building the file rather than predicted. One further conjunct on a hypothesis is a
strict weakening of that hypothesis, so `exists_globalData13_solution_fields_glued_of_barrierHi` is
strictly **stronger** than it was and every clause of its conclusion is character for character
unchanged. See `DEC-P20-barrier-local-boundedness-graded` and `DEC-P20-gevrey-chain-red-build-2`
(closed by this landing).

## Mathematical role

`Limit.globalData13_solution_fields_glued` carries **nine** hypotheses: the seven order-`0` ones of
`Limit.exists_global_regProfileRhsZeroSolution` (`hstep`, `hbarrier`, `hzero`, `hcont`, `hint`,
`hduh`, `heqn`) and two graded ones (`hgradsm`, `hgradgev`). This module supplies eight of them.

**Seven are the graded family's own conjuncts, read at `beta = 0`.**

- `hbarrier` — the graded barrier at order `0`.
  `B (n : R) (sum_i (0 : Fin d -> N) i) = B (n : R) 0`
  (`Limit.MomentData.sum_zero_multiIndex`) and `Limit.momentOf_zero`. **The graded barrier and the
  order-`0` barrier needed no bridging lemma**: the graded one is indexed by the *order*, and its
  value at order `0` is literally the order-`0` constant at that horizon. The same holds for the two
  barrier *hypotheses*: `hbarrierHi` is consumed only inside the continuation, and what reaches the
  assembly is the constructed family's own envelope conjunct.
- `hzero`, `hcont`, `hint`, `hduh`, `heqn` — likewise, through `Limit.momentOf_zero` and
  `Limit.regProfileRhs_zero_eq` (the graded vector field at `beta = 0` is the order-`0` one), with
  `Limit.continuous_of_contDiff_chart` for the fibre continuity.
- `hstep` is the **only** input not read off the family: order-`0` local existence, supplied by
  `Limit.exists_stepFamily_all_radii` at the same standing data, exactly as
  `Limit.exists_global_regProfileHiSolution_of_barrier` supplies it for order-`0` coherence. Under
  the bi-graded barrier the datum radius at horizon `n` is `B n 0`, which moves with `n`, so it is
  the **all-radii** step family and `Limit.glue_coherent_of_unique_graded` that apply here, not the
  fixed-radius `Limit.exists_stepFamily` and `Limit.glue_coherent_of_unique`.

⚠ **The bridge no longer routes through `Limit.globalData13_solution_fields_glued`.** That theorem
binds a *single real* `B` before the horizon, in both its `hbarrier` hypothesis and its envelope
conclusion, so no instantiation of it can carry a horizon-graded envelope. The bridge therefore
assembles the same seven clauses directly from the pieces that are already horizon-graded --
`Limit.glue_solves` at `Sn := fun n => B n 0`, `Limit.glue_coherent_of_unique_graded` fed by
`Limit.exists_stepFamily_all_radii`, and `Limit.S3RegX_gevrey_of_gevBound`,
`Limit.integrable_gevrey_of_gevBound`, `Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` for the
three `GlobalData13` clauses, which never see the envelope at all. It is the same composition
`Limit.globalData13_solution_fields_glued_of_gevBound` performs, at the graded constant.

**`hgradsm` is the family's third conjunct, character for character** — passed through untouched.

**`hgradgev` survives, deliberately.** It is a Gevrey envelope on the family's velocity moments;
nothing landed produces one, and discharging it is a Gevrey-tracked graded continuation
(`MATH-P20-gevrey-upgrade`, and the graded-family blueprint's GATE 3). It is not attempted here.

## Why the headline is existential, and why that is not a weakening

`hgradgev` mentions the family `c`, and `c` is produced by the construction, so it cannot be a
binder of the theorem — there is nothing to bind it to until the continuation has run. The
conclusion therefore exhibits `c`, states the six facts that make it a genuine graded
Duhamel-from-`0` solution family (so the implication that follows is **not** vacuously satisfiable
by a junk `c`, which is what `exists c, P c -> Q c` alone would be), and then asserts the
implication at every `Pp` and `Ghat`. Both are quantified *inside* the existential because the
constructed family depends on neither — a strengthening over hoisting them out.

## Interval and regime

All of `R` for the four solution clauses; `Set.Ici (0 : R)` for the three `GlobalData13` clauses,
inherited verbatim from `Limit.globalData13_solution_fields_glued`. Every `d`, every `0 < eps`,
every `0 <= q0`, every `W` with `C_W > 0` and `gamma >= 1`, every datum and equilibrium admitted by
`Limit.MomentData d q0 Sf0 Sin f0 f_in`, whose own budget `Sin` lies inside the barrier at every
nonnegative horizon (`hSinB`); the truncated multi-index range `multiIndexLeDeg d
floor(Pp.m)`; the weight `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s`.

## Compatibility notes

- **Nothing in `Gevrey/FieldsGlobal.lean` or `Limit/Existence/ContinuationHi.lean` was edited**, at
  the original landing or at the 2026-08-28 regrading. This module is additive; both dependencies
  are consumed at their landed signatures, and the regrading adapted the consumer to the repaired
  producer rather than the other way round.
- **The composition is mechanical, as `ContinuationHi.lean`'s own execution log predicted.** Both
  proofs are assemblies: seven `have`s reading the family at `beta = 0`, one
  `Limit.exists_stepFamily_all_radii` application feeding
  `Limit.glue_coherent_of_unique_graded`, `Limit.glue_solves`, and the three Gevrey consumers of
  `Gevrey/Fields.lean`. No estimate, no new constant, no `MixedCoeffField`-level computation.
- **The order-`0` scalars are the graded functions at `0`.** Branch (F-iii)'s barrier is
  instantiated at `fun n => B n 0` and its equilibrium budget at `Sf0 0`, and its datum `c_in` at
  `f_in 0`. That is forced by `Limit.MomentData`'s own shape and is not a choice.
- **P13's H34-H36 are field positions in `GlobalData13`'s Lean signature, not labels in the source
  tex** — as recorded on `landaudamping_limit_existence_gevrey_fieldsglobal.md` and
  `landaudamping_limit_admissible.md`. No `alignment:` row is owed for them here either; the one row
  this page carries is the continuation half.
- **P22 item A1 added two conjuncts, and both were already inside the bridge's proof.** The graded
  equation is `Limit.momentOf_glue_solves` at the coherence this file already derived, and the
  Gevrey envelope is the `hgev` the three `GlobalData13` consumers were fed and which was then
  discarded. The bridge's proof was refactored so that the coherence derivation lives in
  `momentOf_glue_solves_of_family` and the order-`0` glued block is read off the graded one at
  `beta = 0` (`Limit.momentOf_zero`, `Limit.regProfileRhs_zero_eq`); that removed
  `Limit.glue_solves` from this file's call graph and duplicated nothing. **Both conjuncts are
  strengthenings and no hypothesis moved**, which is why the row above is amended rather than
  re-decided.
- **`momentOf_glue_solves_of_family` is a declaration because of an import-path fact, not a style
  preference.** `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`
  (`Barrier/UnconditionalHi.lean`) needs the same graded equation, and its bridge is
  `Limit.globalData13_solution_fields_glued_of_family_gev` in `Gevrey/ClosureGlobalHi.lean`, which
  does not route through this file's headline. The P22 blueprint's item A1 assumed a single
  four-theorem chain and was one theorem short there; factoring the derivation here is what let the
  correction cost one call rather than a copy of this proof.
- **`momentOf_glue_solves_of_family` carries no `alignment:` row**, for the same reason
  `globalData13_solution_fields_glued_of_family` carries none: it restates
  `Limit.momentOf_glue_solves` with a hypothesis discharged, and makes no new source claim.
- **`globalData13_solution_fields_glued_of_family` carries no `alignment:` row**, for the same
  reason `Limit.momentOf_glue` and `Limit.momentOf_congr_time` carry none on the
  `Gevrey/FieldsGlobal.lean` page: it is an interface restatement of a labelled theorem, with the
  same content and no new source claim.
- **This page is `partial`, not `production`, and the deciding hypothesis is `hgradgev`.** Against
  `scripts/check_page_status.py`'s sharpened test — *does the repo contain a proof of the hypothesis
  for a concrete instance?* — `hbarrierHi` passes (`Limit.barrierHi_of_zero_potential` proves it
  outright at `W = 0` at every datum and every equilibrium, which is the standing on which
  `Limit/Existence/ContinuationHi.lean` is `production`), and `hgradgev` fails: nothing in either
  repository proves a Gevrey envelope for any member of the constructed family, at any instance.
  So the six family conjuncts of the headline are as unconditional as `ContinuationHi.lean`'s
  headline, and the three `GlobalData13` clauses are a gap. Moving `hgradgev` from a binder to an
  antecedent does not change that; it only makes the boundary visible in the type.
- **`Gevrey/FieldsGlobal.lean`'s page reads `production` while carrying the same `hgradgev`, and
  that is a gate blind spot rather than a considered verdict**: `check_page_status.py` examines only
  `production` pages that carry `partial` `alignment:` rows, and that page deliberately carries none
  (P13's H34-H36 are field positions, not tex labels). Filed as
  `DEC-P20b-fieldsglobal-page-status`; not re-statused here, because re-statusing another packet's
  landed page is its own disclosed decision.

## Downstream users

None yet. The consumer is whichever packet assembles a `GlobalData13`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`hgradgev` is not discharged, by design** (`MATH-P20-gevrey-upgrade`). It is the entire residual
  of branch (F-iii) beyond the graded barrier, and this module is what makes that visible: the
  headline's binders now contain nothing else that a landed theorem could supply.
- **`hbarrierHi` is still a hypothesis** (`MATH-P20-apriori-barrier`, bi-graded restatement).
  Discharging the order-`0` barrier does not automatically discharge the graded one.
- **The bi-graded regrading is complete for this module** and
  `DEC-P20-gevrey-chain-red-build` is closed by it. What remains open on the barrier is the barrier
  itself (`MATH-P20-apriori-barrier`) and the two design entries' *other* halves; nothing on this
  page is owed to them.
- **The GATE P20-C(C-i') conjunct is mirrored here and `DEC-P20-gevrey-chain-red-build-2` is closed
  by it.** `DEC-P20-barrier-local-boundedness-graded` stays open, but nothing it now tracks is owed
  by this page: what it tracks is the graded a-priori barrier *estimate* (the P20 blueprint's
  unwritten items 12-20), which lives upstream in `Limit/Existence/`, not in the Gevrey layer.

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
