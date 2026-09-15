---
module_path: LandauDamping/Limit/Existence/ContinuationHi.lean
import_path: LandauDamping.Limit.Existence.ContinuationHi
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:reg-profile
    declaration: momentOf_hasDerivAt_of_duhamelHi
    status: partial
    divergence: "The label's moment equation is delivered on the bounded two-sided interval
      `(-rho, rho)` rather than on `[0, infinity)`. It holds at EVERY multi-index, with no
      truncation, and for any member of the graded iterate class satisfying the Duhamel identity
      from `0` — not only for the constructed Picard limit; the weakening is in the time interval
      alone."
  - label: prop:P00-continuation
    declaration: exists_duhamelHi_radius
    status: partial
    divergence: "The label's continuation iterated a FINITE number `j : N` of times, reaching
      radius `j.r` below a fixed absolute horizon `T`, in the pointwise weighted envelope on the
      coefficient carrier rather than in `X_*`, and with the label's a-priori bound taken as a
      hypothesis (`hbarrierHi`, the graded restatement of `MATH-P20-apriori-barrier`) rather
      than proved. The label asserts `T_eps^max = infinity` directly; this is the induction that
      produces it. Unlike the order-`0` twin `exists_duhamel_radius` it is NOT restricted to
      `alpha = 0` and NOT truncated in `beta`. `hbarrierHi` is asked for only at horizons
      `sigma <= T` and only at `w` with smooth velocity fibres, an interval-integrable graded
      right-hand side and SOME a-priori graded envelope on the window (`exists S : N -> R, forall t
      in Icc (-sigma) sigma, forall beta, EnvBound q0 (S (sum beta)) (momentOf w t beta)`, with `S`
      absent from the conclusion -- the graded transcription of the label's standing
      `f_eps in C([0,T]; X_*)`); all three restrictions weaken the hypothesis and hence strengthen
      this declaration (`DEC-P20-barrier-horizon-uniform`,
      `DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness-graded`)."
  - label: prop:P00-continuation
    declaration: exists_duhamelHi_on_Icc
    status: partial
    divergence: "Same scope as the row above, with the step count chosen as `ceil (rho/r)` so that
      an arbitrary radius `rho` with `rho + r <= T` is reached rather than only the multiples of
      the step length. The a-priori bound is a hypothesis (`MATH-P20-apriori-barrier`, graded,
      restricted to horizons `sigma <= T`, to regular `w`, and to `w` carrying some a-priori graded
      envelope on the window) and the envelope is the pointwise weighted one, not `X_*`."
  - label: prop:P00-continuation
    declaration: exists_family_regProfileHiSolution
    status: partial
    divergence: "The continuation half of the label, at EVERY velocity moment and in the
      pointwise envelope -- an exhausting family of graded Duhamel-from-`0` solutions on
      `[-n, n]`, `n : N`, with member `n` obeying the BI-GRADED barrier at its own horizon,
      `EnvBound q0 (B n (sum beta))`. The barrier is hypothesized rather than proved
      (`MATH-P20-apriori-barrier`, graded by horizon and by order and qualified by GATE P20-C's two
      regularity conjuncts and by branch (C-i')'s a-priori graded envelope on the window,
      `DEC-P20-barrier-local-boundedness-graded`), and the family is indexed by `n : N` with horizon
      exactly `n` rather than by an abstract exhausting sequence of horizons. Unlike the order-`0`
      twin `exists_family_regProfileRhsZeroSolution` it is NOT restricted to `alpha = 0`. The
      datum's own budget `Sin` is a separate function from the barrier, bridged by `hSinB`; the
      landed statement conflated them, which the horizon grading makes impossible
      (`DEC-P20-barrier-horizon-uniform`)."
  - label: prop:P00-continuation
    declaration: momentOf_glue_solves
    status: partial
    divergence: "The assembly step of the label's continuation argument, at EVERY `beta`: a coherent
      graded family of solutions on `[-n, n]` yields one field on all of `R` satisfying
      `eq:reg-profile` at every time and every order, with envelope
      `EnvBound q0 (Bh (glueIndex t) (sum beta))` -- the bi-graded barrier read at the least
      integer horizon covering `t` and at the total order. The family is hypothesized rather than
      continued *in this declaration* (`exists_family_regProfileHiSolution`, in this same module,
      constructs it), and the envelope is the pointwise weighted one rather than `X_*`."
  - label: prop:P00-continuation
    declaration: exists_global_regProfileHiSolution_of_barrier
    status: partial
    divergence: "The label's `T_eps^max = infinity` conclusion at EVERY velocity-moment index, in
      the pointwise weighted envelope on the coefficient carrier rather than in `X_*`, with the
      label's a-priori bound taken as a hypothesis (`hbarrierHi`, the bi-graded restatement of
      `MATH-P20-apriori-barrier`) rather than proved, and with the conclusion correspondingly read
      at the covering horizon, `EnvBound q0 (B (glueIndex t) (sum beta))`, rather than at one
      constant for all time. That is the ONLY narrowing beyond the carrier:
      the exhausting family is constructed, not hypothesized, and the moment index is neither fixed
      at `alpha = 0` (the order-`0` twin
      `exists_global_regProfileRhsZeroSolution_of_barrier` is, `DEC-P20-moment-construction`) nor
      truncated. The horizon grading is what the label proves -- its constant grows with `T` -- so
      it is a repair of a landed statement that was strictly STRONGER than the label, not a
      narrowing of the label (`DEC-P20-barrier-horizon-uniform`). `hbarrierHi`'s quantified `w`
      additionally carries smooth velocity fibres, an interval-integrable graded right-hand side,
      and SOME a-priori graded envelope on the window with `S : N -> R` existentially bound and
      absent from the conclusion -- the last being the graded transcription of the label's standing
      `f_eps in C([0,T]; X_*)`, which the label assumes and does not conclude. Each is a further
      weakening of the hypothesis and hence a strengthening of this declaration
      (`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness-graded`)."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - continuation
  - global-existence
  - moment-hierarchy
  - headline
---

# `LandauDamping/Limit/Existence/ContinuationHi.lean`

P20b **"Tier 2", File 2** — the graded exhausting family, the graded glue, the graded global
headline, and the headline's non-vacuity. Blueprint items Cg6–Cg12, plus **Cg13**, the non-vacuity
trio the File-1 execution log flagged as owed here.

## What this module is for

`Limit/Existence/ExtendHi.lean` (File 1) lengthens a graded Duhamel-from-`0` solution by one fixed
step at each end. This module iterates that step to every radius, assembles an exhausting family
covering `[-n, n]` at every `n : N`, and glues the family into a **single** field on all of `R`
whose **every** velocity moment solves `eq:reg-profile` as a genuine two-sided derivative.

It stands to `Limit/Existence/Continuation.lean` (order `0`) exactly as `ExtendHi.lean` stands to
`Extend.lean`: same induction, same glue, an extra `forall beta` threaded through every statement.

## Main theorems

- `PicardSetupHi.retarget`, `exists_stepFamilyHi` — the graded step family, made uniform in the
  **restart datum**. See "Compatibility notes" below; these two are the only genuinely new
  infrastructure in the file.
- `momentOf_hasDerivAt_of_duhamelHi` (Cg6) — a graded Duhamel-from-`0` solution in the graded
  iterate class satisfies `eq:reg-profile` at every moment, at every interior time. Needed one level
  up from `momentOf_picardLimitZero_hasDerivAt` because the continuation's field is a *stitch* of
  Picard limits, not a Picard limit.
- `exists_duhamelHi_radius` (Cg7) — the graded extension step iterated to radius `j.r`, by induction
  on `j : N`.
- `exists_duhamelHi_on_Icc` (Cg8) — any radius `rho` with `rho + r <= T`, at `j := ceil (rho/r)`
  steps.
- `exists_family_regProfileHiSolution` (Cg9) — **the key deliverable**: the graded exhausting
  family, six conjuncts (pinning, graded barrier, graded smoothness, graded integrability, graded
  Duhamel identity, graded equation).
- `momentOf_coherent_of_unique` (Cg10) — coherence of every moment, from order-`0` coherence alone.
- `momentOf_glue_solves` (Cg11) — the graded assembly half.
- `exists_global_regProfileHiSolution_of_barrier` (Cg12) — **the headline**.
- `regProfileRhs_zero_potential`, `barrierHi_of_zero_potential`, `exists_global_regProfileHiSolution_of_barrier_nonvacuous` (Cg13) — the headline's hypothesis
  bundle is not vacuous.

## Mathematical role

The second and third conjuncts of `exists_family_regProfileHiSolution` are **exactly** GATE
P20b-F(F-iii)'s graded hypotheses `hgradenv` (a per-order polynomial envelope on each member's own
horizon) and `hgradsm` (`C^infinity` velocity fibres), at every `n`, discharged unconditionally
except for the graded barrier. A caller instantiating (F-iii) supplies this theorem's output instead
of hypothesizing them.

⚠ **This is infrastructure narrowing (F-iii)'s hypothesis list, not a closing move** — the gate's
own decision (GATE 1, branch (c)) says so, and the packet's scope question adds the sharper reading:
once `hgradgev` (the *Gevrey* envelope) is hypothesized outright, `hgradenv` is an **unused binder**
in `Gevrey/FieldsGlobal.lean`, so the conjunct this module supplies for it is not, on current
information, load-bearing for closing (F-iii). What is load-bearing is `hgradsm`, plus the
stitch/extend/continuation pattern over `RegIterHi` that a future Gevrey-tracked stitch would reuse.
`hgradgev` is out of scope by GATE 3 (`MATH-P20-gevrey-upgrade`).

## Four things that are load-bearing and easy to miss

1. **Coherence of the graded family costs nothing.** `Limit.momentOf c t beta` is a functional of
   the single value `c t`, so an equality of *fields* `c m t = c n t` transports to every moment at
   once (`momentOf_coherent_of_unique`, one `momentOf_apply` rewrite). The family's **zeroth**
   moment literally *is* an order-`0` Duhamel family, so the landed
   `glue_coherent_of_unique_graded` applies to it verbatim and the lift is free. **No graded
   analogue of `duhamel_unique_long` exists or is needed** — this was the one place a naive
   transposition might have expected genuinely new uniqueness mathematics. (Since the horizon
   regrading the *graded* order-`0` coherence lemma is the one that applies, fed by
   `Limit.exists_stepFamily_all_radii`: member `n`'s zeroth-moment envelope is now `B n 0`, which
   moves with the horizon, so the comparison of members `i <= j` runs at the larger radius `B j 0`.
   The single-constant `glue_coherent_of_unique` and `exists_stepFamily` are no longer used by this
   file.)
2. **Nothing about the glue is regraded.** `Limit.glue`, `glueIndex`, `glue_apply`, `glue_eq_of_le`
   and `abs_le_glueIndex` are reused verbatim from `Existence/Glue.lean`, for the same reason.
3. **The step family had to be made uniform in the restart datum, and that is not an extra
   estimate.** `exists_picardSetupHi` returns a setup for the ONE datum carried by the
   `Limit.MomentData` it is given, whereas the continuation restarts at a *new* datum (the previous
   solution's moments at the junction) at every step. Order `0` has this uniformity in the statement
   already (`exists_picardSetup` quantifies over `u_in` inside its `exists r`); the graded statement
   does not. The `r` it exhibits is a `min` of five quantities built from `(eps, q0, T, C_W, Sf0 0,
   Sin 0)` alone, and every numeric field of the resulting bundle is a function of those — the datum
   occurs only in `hbase.hin`, `hbase.hincont` and `hdata`. `PicardSetupHi.retarget` transplants
   accordingly; `exists_stepFamilyHi` is the resulting uniform form.
4. **The base case of the radius induction needs the datum inside the BUDGET, not merely inside the
   barrier.** At order `0` the base case is `hin.mono (B <= B + 1)`, free. Graded, the analogue is
   `B n <= momentBudget d heps q0 r T C_W (B 0 + 1) Sf0 B n`, which is
   `PicardSetupHi.sin_le_budget` and needs an actual setup — hence the hypothesis `hrT : r <= T` on
   `exists_duhamelHi_radius`, spent exactly once, to produce one setup at base time `0`. Every
   caller has it (`exists_duhamelHi_on_Icc` from `rho + r <= T` and `0 <= rho`).

## Compatibility notes — deviations from the blueprint's item text, all disclosed

- **`HYG-continuationhi-file-split`.** This file crossed `AGENTS.md`'s ~800-line hard cap during the
  P20 graded barrier packet (798 lines at the P20b "Tier 2" File 2 landing, 1089 by the barrier's
  close), and no register entry covered it until the whole-packet audit's B1 finding filed one.
  Disclosed rather than split here — splitting a landed, heavily cross-referenced file is a real
  structural edit, not a side effect of an audit. Natural seams for a future split: the graded
  Duhamel/Picard-iterate chain, the family/glue assembly, and the `W = 0` nonvacuity block.

- **`PicardSetupHi.retarget` and `exists_stepFamilyHi` are new declarations the blueprint does not
  list.** They are what makes Cg9's `hstepHi` argument constructible at all (point 3 above); the
  blueprint's Cg9 sketch says "run `exists_picardSetupHi` at `T := n + 1`, exactly as order-`0`'s
  family runs `exists_picardSetup`", which is right about the shape and silent about the fact that
  the two landed statements differ in *where* the datum is quantified. Their long-term home is
  `Limit/Existence/HiSetup.lean`, next to `PicardSetupHi`; they are declared here because that file
  was not this packet's to edit. Filed as `DEC-P20b-hi-stepfamily-home`.
- **`exists_duhamelHi_radius` carries `hrT : r <= T`**, which the blueprint's Cg7 does not list.
  See point 4 above. It is discharged at every call site with no new hypothesis on the caller.
- **`exists_family_regProfileHiSolution` and
  `exists_global_regProfileHiSolution_of_barrier` take one `Limit.MomentData` argument** where the
  blueprint lists eight flat hypotheses (`hf0vel`, `hf0sm`, `hf0env`, `hf0mono`, `hinvel`, `hinsm`,
  `hin`, `hBmono`). `Limit.MomentData d q0 Sf0 Sin f0 f_in` **is** exactly those eight, and it is
  the shape `exists_picardSetupHi` itself takes. Strength is unchanged. GATE 2's "flat hypotheses
  over a bundle" decision was about `hstepHi`/`hbarrierHi` — hypothesis *functions* mirroring
  order-`0`'s `hstep`/`hbarrier` — and both of those are flat here, as decided. Since the horizon
  regrading the bundle's budget slot carries the **datum's own** budget `Sin`, not the barrier
  (see the GATE P20-A note below), and the two monotonicity facts about the barrier
  (`hBorder`, `hBhorizon`) plus the bridge `hSinB` are three further flat hypotheses.
- **`exists_family_regProfileHiSolution` has a sixth conjunct the blueprint's Cg9 does not list**:
  graded interval-integrability of the order-`beta` integrand. Order-`0`'s own family theorem
  carries the same conjunct, and `glue_coherent_of_unique` consumes it; without it Cg12 cannot reach
  order-`0` coherence. It is a strengthening, produced by
  `RegIterHi.intervalIntegrable_regProfileRhs_momentOf` inside the same proof.
- **`momentOf_glue_solves`'s envelope conclusion is BI-graded, and this note records a correction
  that has itself been corrected.** Cg11 as printed in the P20b blueprint concludes
  `EnvBound q0 (Bh (glueIndex t))`, transcribing order-`0`'s **horizon**-indexed envelope
  `Sn : N -> R`; the landed declaration replaced it by the **order**-indexed
  `EnvBound q0 (Bh (sum_i beta_i))` on the grounds that "that is the one `prop:P00-continuation`
  needs". **GATE P20-A falsified that last clause** (2026-08-28): the label needs *both* gradings,
  because its constant grows with the horizon. `Bh : R -> N -> R`, `henv` reads
  `Bh (n : R) (sum_i beta_i)` at member `n`, and the conclusion is
  `EnvBound q0 (Bh (glueIndex t) (sum_i beta_i))`. The order grading was right and is not undone;
  the horizon grading was dropped as redundant and it is not
  (`DEC-P20-barrier-horizon-uniform`).
- **GATE P20-A branch (A-i) applied, graded form, disclosed** (2026-08-28). The barrier is now
  `B : R -> N -> R`, monotone in each slot (`hBorder`, `hBhorizon`), read at the horizon `sigma` and
  at the total order. The landed `hbarrierHi` graded by the order alone, i.e. one envelope ball
  serving every finite window at once — strictly stronger than `prop:P00-continuation`, and
  dischargeable nowhere in the tree but at `W = 0`. **The one structural item is the
  `Sin`/`B` decoupling.** Every landed call site passed `D : MomentData d q0 Sf0 B f0 f_in`, i.e.
  the barrier *was* the datum's budget argument; under `B : R -> N -> R` that no longer typechecks,
  and partially applying `B` at a fixed horizon would silently reinstate the single horizon. The
  datum's budget is therefore its own `Sin : N -> R` — `MomentData`'s existing independent slot —
  with `hSinB : forall sigma n, 0 <= sigma -> Sin n <= B sigma n` bridging. `Limit.momentBudget`,
  `Limit.gevRhsConst` and `Limit.PicardSetupHi` needed **no** definitional change; at each member
  the datum is re-budgeted from `Sin` to `B (n + 1)` by `Limit.EnvBound.mono` on `hinenv` plus
  `hBorder` for `hinmono`, which is the whole of it. The continuation internals
  (`exists_duhamelHi_extend`/`_radius`/`_on_Icc`) keep a single order-graded `B : N -> R` and merely
  restrict their `hbarrierHi` to `sigma <= T`; the family sharpens its member's envelope from
  `B (n + 1)` back to `B n` by one further barrier application, exactly as at order `0`.
- **GATE P20-C branch (C-i) applied, graded form, disclosed** (2026-08-28). `hbarrierHi`'s
  quantified `w` gained two conjuncts ahead of the Duhamel identity: **smooth** velocity fibres (the
  graded class's `hsm` field, not mere continuity) and interval-integrability of the order-`beta`
  right-hand side at every `beta`. **The gate's "at no cost" claim was verified by doing it, and it
  held.** There are exactly **three** applications of `hbarrierHi` in the graded chain — two inside
  `exists_duhamelHi_extend` (on the incoming solution and on the stitched field) and one inside
  `exists_family_regProfileHiSolution` (the sharpening from `B (n + 1)` to `B n`) — the same count
  as the order-`0` chain, checked independently rather than assumed. At each a `Limit.RegIterHi` is
  in hand, whose `hsm` field IS the first conjunct and whose membership feeds
  `Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf` for the second; inside the family the
  two facts supplied are literally the family's own third and fourth conclusion clauses, so that
  site cost nothing at all. `barrierHi_of_zero_potential` — the one site that PRODUCES a barrier
  rather than consuming one — proves the stronger shape ignoring both conjuncts, since at `W = 0`
  every moment is the datum's own and the integrand is identically `0`
  (`DEC-P20-barrier-regularity-hypotheses`).
- **GATE P20-C branch (C-i') applied, graded form, disclosed** (2026-08-29). `hbarrierHi`'s
  quantified `w` gained a **third** conjunct in the same position: `exists S : N -> R, forall t in
  Set.Icc (-sigma) sigma, forall beta, EnvBound q0 (S (sum_i beta_i)) (momentOf w t beta)`, with `S`
  existentially bound and **absent from the conclusion**. It is the exact graded mirror of the slot
  the order-`0` `hbarrier` gained on the same day, and it is order-graded rather than a single real
  because the envelope of a `beta`-th moment is not the envelope of the field; its shape was fixed
  against `Limit.RegIterHi.henv`, which it reproduces verbatim, rather than transcribed from the
  register entry that anticipated it. What it buys: at order `0` the (C-i) conjuncts were measured
  insufficient for the envelope Gronwall — both are pointwise in `(k, eta)`, so the envelope
  supremum is lower semicontinuous but need not be locally finite, and the openness half of the
  continuous induction has no input — and without the slot the barrier is a claim about arbitrary
  functions satisfying an integral identity rather than the label's continuation criterion for a
  solution already in the space. **The "free at every call site" claim was verified by doing it,
  and it held at all three applications, with one refinement worth recording.** The two inside
  `exists_duhamelHi_extend` supply `S := Limit.momentBudget d heps q0 r T C_W (B 0 + 1) Sf0 B` from
  `RegIterHi.henv`, on `hclass` and on `regIterHi_stitch`'s output respectively. The third, the
  sharpening inside `exists_family_regProfileHiSolution`, is **not** free in the cheap way order `0`
  turned out to be: order `0` found the slot already returned as `exists_duhamel_on_Icc`'s second
  conclusion clause, whereas the graded `exists_duhamelHi_on_Icc` returns its envelope at the
  BARRIER `B`, not at the budget, and that clause is `_henv`-discarded there — so the graded site
  goes back to the member's own class, `hclass.henv`, at
  `Limit.momentBudget d heps q0 r (n + 1) C_W (B (n+1) 0 + 1) Sf0 (B (n+1))`. A fourth site, the
  `hbarT` horizon-coarsening lambda inside the same theorem, forwards the slot unchanged. Total:
  three forwarding `have`s and one lambda binder, no new lemma, no other proof line changed.
  `barrierHi_of_zero_potential` proves the stronger shape using none of the three conjuncts
  (`DEC-P20-barrier-local-boundedness-graded`).
- **`momentOf_coherent_of_unique` drops the blueprint's `{eps q0 B Bh Sf0 C_W gamma W f0 f_in}`
  binders**, none of which occurs in the statement. Dropping unused binders strengthens nothing and
  weakens nothing; it makes the "coherence is free" content visible.
- **Two `alignment:` rows are landed `partial` where the blueprint says `faithfulness: exact`, and
  the judgement is flagged for the auditor.** `momentOf_hasDerivAt_of_duhamelHi` (Cg6) delivers
  `eq:reg-profile` on a bounded two-sided interval rather than on `[0, infinity)` — the same
  divergence the audited `momentOf_picardLimitZero_hasDerivAt` row already carries, which survives
  regrading. `momentOf_glue_solves` (Cg11) hypothesizes the family rather than continuing it *in
  that declaration* — the same divergence the audited order-`0` `glue_solves` row carries. Revisit
  if the auditor judges otherwise.
- **`Limit.momentOf_congr_time`** — the "a field equality transports every moment" helper — still
  exists only in `Limit/Existence/Gevrey/FieldsGlobal.lean`, a module this one neither imports nor
  is imported by. As in File 1, the two proofs that need it carry it as a local `have` rather than
  declaring a twin. Its right home is `Limit/Existence/Moments.lean`; the move is filed as
  `DEC-P20b-momentof-congr-time-home`.

## Non-vacuity (Cg13), and what it does and does not show

`run_acceleration.md` §7 ("a witness without a nondegeneracy conclusion closes nothing") and §8.4
("test the abstract bundle at its most degenerate parameter immediately"). At `W = 0`:
`regProfileRhs_zero_potential` shows the graded vector field vanishes at every multi-index (both
terms are built from `FieldTrace.fieldCoeff`, whose `W-hat(l)` factor is the only place `W` enters;
the graded quadratic term additionally passes through `Limit.sepsMoment`, a finite `Finset.Iic beta`
sum each of whose summands carries that same vanishing factor). `barrierHi_of_zero_potential` then
makes the graded barrier a **theorem** at every datum, every equilibrium and every horizon-monotone
`B` dominating the datum at horizon `0`, and
`exists_global_regProfileHiSolution_of_barrier_nonvacuous` runs the headline there. Both gates are
free at this site: the bi-grading costs one `Limit.EnvBound.mono` against `hBhorizon`, and the two
regularity conjuncts are simply not used (at `W = 0` the graded integrand is identically zero).

⚠ This is an implication, not a witness. It shows the hypothesis conjunction does not *force* a
degenerate datum, by removing the argument that could force it; it does not exhibit a concrete
nonzero `f^in`/`f^0` inhabiting `Limit.MomentData` (easy from a Schwartz bump, but none is landed
here), and it does **not** exhibit an instance at a nonzero potential — at `W = 0` the graded
equation degenerates to `d_t a_beta = 0` at every `beta`. A nondegenerate-potential instance needs
the graded barrier itself.

## Downstream users

`Limit/Existence/Gevrey/FieldsGlobalHi.lean` (P20b Layer G4d, landed 2026-08-28) is the consumer
this section anticipated: it composes `exists_family_regProfileHiSolution` with
`Gevrey/FieldsGlobal.lean`'s `Limit.globalData13_solution_fields_glued` (GATE P20b-F branch
(F-iii), landed conditional). The prediction held exactly — `hgradsm` is, character for character,
the third conjunct of `exists_family_regProfileHiSolution`; the seven order-`0` hypotheses are that
family's zeroth moment (plus `Limit.exists_stepFamily` for `hstep`, as in `Cg12`'s own proof); and
eight of nine inputs are supplied, leaving `hgradgev` (`MATH-P20-gevrey-upgrade`) plus the graded
barrier. **The composition is still not written here**; nothing in this module imports `Gevrey/`,
and the new module imports this one rather than the reverse.

⚠ **That consumer, and `Gevrey/ClosureGlobalHi.lean`, were briefly red against this module — again,
for the same structural reason and for the second time. Both build again as of 2026-08-29 and
`DEC-P20-gevrey-chain-red-build-2` is CLOSED.** The 2026-08-28 graded repair
(GATE P20-A(A-i) + GATE P20-C(C-i)) changed `exists_family_regProfileHiSolution`'s hypothesis list
and broke both files; that break was filed as `DEC-P20-gevrey-chain-red-build` and CLOSED the same
day by a follow-up invocation that regraded them. The 2026-08-29 repair (GATE P20-C branch (C-i'))
added one more conjunct to the same hypothesis and broke them the same way. Measured, not predicted:
**two files, one call site each, one identical error** —
`Gevrey/FieldsGlobalHi.lean:335` and `Gevrey/ClosureGlobalHi.lean:459`, both reading
`exists_family_regProfileHiSolution ... hSinB hbarrierHi`, an application type mismatch because
their own `hbarrierHi` hypothesis lacked the new `exists S : N -> R, ...` arrow. Neither file
**applies** `hbarrierHi` — both forward it verbatim — so the repair was a pure signature mirror: add
the same conjunct, in the same position, to each declaration's own `hbarrierHi`, with no proof-body
change whatsoever. **That prediction was verified by carrying it out**, in the follow-up invocation
this entry was written for: four added lines across the two files, no proof line touched, no
conclusion moved, both files green and the whole tree with them. The `Gevrey/` layer was out of the
*filing* invocation's scope, exactly as it was out of the 2026-08-28 one. A disclosed, deliberate
red edge, not an accident — and now a closed one
(`DEC-P20-gevrey-chain-red-build-2`).

## Deferred tasks

`MATH-P20-apriori-barrier` — the barrier is still a hypothesis, now in a bi-graded form
(`hbarrierHi`, graded by horizon and by velocity-moment order and qualified by GATE P20-C's two
regularity conjuncts and by branch (C-i')'s a-priori graded envelope). Discharging the order-`0`
barrier — done on 2026-08-29, `Limit.barrier_regProfileRhsZero` — does **not** discharge the graded
one, and the difference is not stylistic: that theorem concludes an envelope for the FIELD, i.e.
for the order-`0` moment alone, and asserts nothing at any `beta != 0`. There is no graded analogue
in the tree and no lemma lifting one to the other (there could not be: the moments genuinely grow
with the order, which is why `hbarrierHi`'s `B` is order-graded in the first place). The graded
estimate is the P20 blueprint's items 12–20, which §6 leaves unwritten by design — "specified only
after items 1–11 land", shape given as a `momentBudget`-style `Nat.rec` over the total order with
one `gronwall_forced_growth` per order and `S-hat(n-1)`'s bound as the forcing. **Consequently no
graded analogue of `Limit.exists_global_regProfileRhsZeroSolution_unconditional` can be built from
what is landed**; the shape repair is a prerequisite for that estimate, not a substitute for it.
`DEC-P20-barrier-local-boundedness-graded` — the SHAPE half is applied to this file **and, since
2026-08-29, to the two `Gevrey/` files as well**; what remains on that entry is the graded estimate
above, and nothing else.
`DEC-P20-gevrey-chain-red-build-2` — CLOSED 2026-08-29. `Gevrey/FieldsGlobalHi.lean` and
`Gevrey/ClosureGlobalHi.lean` mirror the new conjunct on their own `hbarrierHi`, and the whole-tree
build is green again.
`DEC-P20-barrier-horizon-uniform` and `DEC-P20-barrier-regularity-hypotheses` — both gates are now
APPLIED to this file; what remains open on them is the `Limit/Existence/Gevrey/` layer, and the
three order-`0` specializations (`Limit.exists_stepFamily`, `Limit.glue_coherent_of_unique`,
`Limit.envBound_glue_of_barrier`) that were retained for it and that this module no longer uses.
`MATH-P20-gevrey-upgrade` / `DEC-P20b-gevrey-fieldset` — branch (F-iii)'s `hgradgev` is out of this
blueprint's scope by GATE 3 and is untouched here.
`DEC-P20b-hi-stepfamily-home` — `PicardSetupHi.retarget` and `exists_stepFamilyHi` belong in
`Limit/Existence/HiSetup.lean`.
`DEC-P20b-momentof-congr-time-home` — `Limit.momentOf_congr_time` belongs in
`Limit/Existence/Moments.lean`, shared between `Gevrey/FieldsGlobal.lean`, `ExtendHi.lean` and this
module.
