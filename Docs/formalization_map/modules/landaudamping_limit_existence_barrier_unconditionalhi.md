---
module_path: LandauDamping/Limit/Existence/Barrier/UnconditionalHi.lean
import_path: LandauDamping.Limit.Existence.Barrier.UnconditionalHi
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: exists_global_regProfileHiSolution_unconditional
    status: partial
    divergence: "The label's `T_eps^max = infinity` conclusion together with its a-priori bound at
      **every** velocity-moment order, with **no** barrier hypothesis left over: the bound is
      supplied by `Limit.barrier_regProfileHi` rather than assumed, which is what distinguishes
      this declaration from `Limit.exists_global_regProfileHiSolution_of_barrier`. It is narrower
      than the label in five disclosed ways, all of them
      `Limit.barrier_regProfileHi`'s and none introduced here. (1) The bound lives in the pointwise
      weighted envelope `Limit.EnvBound` on the coefficient carrier rather than in `X_*`
      (`MATH-P20-envelope-not-xlow`), and its constant is horizon-graded, read at
      `(Limit.glueIndex t : R) = ceil |t|`, which is faithful to the label's own `T`-dependent
      constant (`DEC-P20-barrier-horizon-uniform`). (2) The estimate is two-sided in time where the
      label states `[0, T]`. (3) It carries conjugate-symmetry hypotheses on `W-hat`, on the
      equilibrium and on the datum, and the datum's `L^2` size, which `ass:P00-potential` as landed
      does not supply (`MATH-P08-Wreal`) -- the solution's own conjugate symmetry is proved rather
      than assumed. (4) It needs `(d : R) < q0`, which the label does not state
      (`MATH-P20-barrier-q0-threshold`). (5) Its order-`0` value is `max 1` of the order-`0`
      barrier's, so at that one order it is strictly weaker than
      `Limit.exists_global_regProfileRhsZeroSolution_unconditional` and supersedes nothing
      (`DEC-P20-graded-order0-clamp`). There is **no** `alpha = 0` restriction and **no** truncation
      in the multi-index."
  - label: prop:P00-continuation
    declaration: exists_family_regProfileHiSolution_unconditional
    status: partial
    divergence: "The label's continuation criterion run to an exhausting family of graded
      solutions, with **no** barrier hypothesis: the `n`-th member solves the graded Duhamel
      problem on `[-n, n]` at every multi-index and obeys the bi-graded bound at the horizon `n`.
      Narrower than the label in exactly `Limit.barrier_regProfileHi`'s five disclosed ways -- the
      envelope carrier and the horizon grading, two-sidedness in time, `MATH-P08-Wreal`'s three
      conjugate symmetries plus the datum's `L^2` size, `(d : R) < q0`, and the order-`0` `max 1`
      clamp -- and in no other. The family is constructed, not hypothesized."
  - label: prop:P00-continuation
    declaration: exists_globalData13_solution_fields_glued_of_barrierHi_unconditional
    status: partial
    divergence: "The label composed with the `GlobalData13` field bridge, with **no** barrier
      hypothesis. Narrower than the label in `Limit.barrier_regProfileHi`'s five disclosed ways
      (the envelope carrier and the horizon grading, two-sidedness in time, `MATH-P08-Wreal`'s
      three conjugate symmetries plus the datum's `L^2` size, `(d : R) < q0`, and the order-`0`
      `max 1` clamp), and additionally in that the three `GlobalData13` clauses are delivered only
      under an assumed graded Gevrey envelope `hgradgev` on the constructed family
      (`MATH-P20-gevrey-upgrade`). That last one is **not** a barrier hypothesis: it is carried
      verbatim from the parent, it sits inside the conclusion as an implication rather than as a
      hypothesis of the theorem, and nothing in this module touches it.
      **STRENGTHENED 2026-08-29 (P22 item A1).** Two conjuncts were added to the implication's
      consequent and no hypothesis moved: the GRADED equation
      `HasDerivAt (fun s => momentOf (glue c) s beta k eta) (regProfileRhs eps W f0 t
      (momentOf (glue c) t) beta k eta) t` at every real time and every multi-index (the glued
      block's fifth clause), and the pointwise Gevrey envelope at radius
      `Limit.gevUpgradeRadius Pp tau`, at the same `Ghat` the antecedent supplies. Both are
      forwarded verbatim from the parent; this module's proof is unchanged."
  - label: prop:P00-continuation
    declaration: exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional
    status: partial
    divergence: "The label composed with the `GlobalData13` field bridge at a Gevrey hypothesis on
      the DATA alone, with **no** barrier hypothesis -- the strongest of the four. Narrower than
      the label in `Limit.barrier_regProfileHi`'s five disclosed ways (the envelope carrier and the
      horizon grading, two-sidedness in time, `MATH-P08-Wreal`'s three conjugate symmetries plus
      the datum's `L^2` size, `(d : R) < q0`, and the order-`0` `max 1` clamp), and additionally in
      that the three `GlobalData13` clauses hold at every `Pp` for which the equilibrium and datum
      carry `Limit.GevData`'s mode-uniform Gevrey envelopes, whose datum half
      `Limit.InitialClass.hbddin` supplies only mode by mode. That narrowing is inherited verbatim
      from the parent and is not a barrier hypothesis.
      **STRENGTHENED 2026-08-29 (P22 item A1), and here the two conjuncts are DERIVED rather than
      forwarded.** The implication's consequent gains the GRADED equation at every real time and
      every multi-index, and the pointwise Gevrey envelope at radius
      `Limit.gevUpgradeRadius Pp tau` at the explicit constant
      `Limit.gevFamilyConst d heps Pp (gevUpgradeRadius Pp tau) (glueIndex tau) C_W
      (barrierHi ... (glueIndex tau) 0) Gf0 Gin tau (barrierHi ... (glueIndex tau))`, which is
      `tau`-GRADED and not uniform -- that is what `Limit.gevBound_momentOf_glue_graded` proves and
      what the three `GlobalData13` consumers spend. Neither adds a hypothesis. They are proved
      here rather than forwarded because this discharge's parent
      `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev` routes through
      `Gevrey/ClosureGlobalHi.lean`, not through `Gevrey/FieldsGlobalHi.lean` where P22 item A1
      placed them; the proofs are one call each
      (`Limit.momentOf_glue_solves_of_family`, `Limit.gevBound_momentOf_glue_graded`) on the family
      this theorem already exhibits.
      **STRENGTHENED AGAIN 2026-08-30 (P23 item G1), and this one is forwarded, not derived.** A
      third conjunct joins the implication's consequent: the same Gevrey envelope at EVERY
      admissible radius `0 <= lam' < Pp.lam1`, not only at `Limit.gevUpgradeRadius Pp tau`. It comes
      verbatim from the parent, whose own source is `Limit.gevBound_momentOf_glue_graded_at`. No
      hypothesis moves and no landed clause changes; the point of the freedom is that the landed
      radius moves with `tau`, so nothing weaker lets a single `Limit.GevBound` cover a window of
      times (`Limit.gevWindow_of_solution`, `Limit/GlobalData/GevWindow.lean`)."
tags:
  - landau-damping
  - p20
  - barrier
  - graded
  - continuation
  - global-existence
  - reg-profile
  - existence-theory
  - headline
---

# `LandauDamping/Limit/Existence/Barrier/UnconditionalHi.lean`

The closing module of the P20 barrier packet, and the graded twin of `Barrier/Unconditional.lean`:
**the graded chain's four `hbarrierHi` consumers, with no barrier hypothesis**. Blueprint §10 item
23, GATE P20-G branch (G-i) as decided — all four, not one.

## Main theorems

- `barrier_regProfileHi_grade` — item 22 read at the globally-monotone grading
  `Limit.barrierGradeHi`. The single term that fills the `hbarrierHi` slot, at all four sites.
- `exists_family_regProfileHiSolution_unconditional` — the graded exhausting family, barrier-free.
- `exists_global_regProfileHiSolution_unconditional` — **the graded global headline**: one field on
  all of `R` solving `eq:reg-profile` at every multi-index with no truncation, obeying
  `EnvBound q0 (Limit.barrierHi ... (glueIndex t) (sum_i beta_i))` at every time and order, with no
  barrier hypothesis.
- `exists_globalData13_solution_fields_glued_of_barrierHi_unconditional` — branch (F-iii)'s
  `GlobalData13` bridge, barrier-free, still under the assumed graded Gevrey envelope `hgradgev`.
- `exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional` — the same bridge with
  the Gevrey hypothesis on the **data alone** (`Limit.GevData`), barrier-free. The strongest of the
  four.

## P23 item G1: a radius-free clause added 2026-08-30

The implication's consequent in discharge 4 gained a further conjunct, forwarded verbatim from the
bridge in `Gevrey/ClosureGlobalHi.lean` (`Limit.gevBound_momentOf_glue_graded_at`):

    forall lam', 0 <= lam' -> lam' < Pp.lam1 -> forall tau in Set.Ici 0, forall alpha in
      multiIndexLeDeg d floor(Pp.m), GevBound lam' Pp.sstar (gevFamilyConst ... lam' ... tau ...)
        (momentOf (glue c) tau alpha)

**No hypothesis moved**, so discharge 4 is strictly stronger than it was and the `alignment:`
divergence above still says exactly what is narrower. The reason the radius has to be free is not
bookkeeping: `Limit.gevUpgradeRadius Pp tau` moves with `tau`, so the pre-existing clause is an
envelope at a *different* radius at every time and no single `Limit.GevBound` covers a window of
times. `Limit/GlobalData/GevWindow.lean` (P23 items G2/G2') is what consumes the free radius.

`Limit/Forcing/TraceR.lean`'s `obtain` on this conclusion gained one further `-`; that is the only
edit outside the propagation chain, and it changes no statement.

## Mathematical role

`Limit.barrier_regProfileHi` proves the bi-graded a-priori barrier; four landed headlines assumed
it. This module composes them, and the compositions are the concrete evidence that the graded form
of `MATH-P20-apriori-barrier` is genuinely discharged rather than asserted: `hbarrierHi` is fed
into the slot by the type checker, and none of the four theorems above carries it.

GATE P20-G's own verification — *"all four take `hbarrierHi` character for character"* — was
re-checked by doing it. One glue lemma serves all four unchanged, and the three grading slots
`hBorder`/`hBhorizon`/`hSinB` are item 15's `Limit.barrierGradeHi_order`,
`Limit.barrierGradeHi_horizon` and `Limit.Sin_le_barrierGradeHi` verbatim, which is what those
lemmas were built for.

## What "unconditional" means here, and what it does not mean

**Unconditional in the barrier, and in nothing else.** What remains, none of it introduced here:

- the standing data bundle `Limit.MomentData`;
- GATE P20-E branch (E-i)'s five order-`0`-inherited hypotheses — `(d : R) < q0` in place of the
  parents' `0 <= q0`, conjugate symmetry of `W-hat`, of the equilibrium and of the datum, and the
  datum's `L^2` size. The *solution's* own conjugate symmetry is proved, not assumed;
- for the two Gevrey bridges, their own Gevrey hypothesis, **untouched and still open**:
  `hgradgev` (`MATH-P20-gevrey-upgrade`) in one, `Limit.GevData`'s mode-uniform datum half in the
  other. Neither is a barrier hypothesis, and both sit inside the conclusion as implications;
- every disclosed narrowing of item 22: the envelope carrier (`MATH-P20-envelope-not-xlow`), the
  horizon grading, the two-sided window, the a-priori graded local envelope on the quantified `w`,
  and the `max 1` clamp at order `0`.

**These theorems supersede nothing at order `0`.** By the clamp they are there strictly weaker than
`Limit.exists_global_regProfileRhsZeroSolution_unconditional`; the two grades are complementary.

## Compatibility notes

- **The clamp appears in no statement.** Every conclusion is restated at `Limit.barrierHi` itself
  through `Limit.barrierGradeHi_of_nonneg`, which applies because each is read only at
  `(Limit.glueIndex t : R) >= 0` or at a natural-number horizon `(n : R) >= 0`.
- **The intermediate continuation lemmas keep their `hbarrierHi`, by design.**
  `Limit.exists_duhamelHi_extend`, `Limit.exists_duhamelHi_radius` and
  `Limit.exists_duhamelHi_on_Icc` still take it, restricted to `sigma <= T`; they are the machinery
  the four headlines run, and each headline supplies their slot from its own. Nothing is owed
  there.
- **The order-`0` family theorem is NOT discharged, and that asymmetry is deliberate.**
  `Limit.exists_family_regProfileRhsZeroSolution` (`Limit/Existence/Continuation.lean`) still
  carries `hbarrier`; `Barrier/Unconditional.lean` discharged only the order-`0` *global* headline.
  `Limit.barrier_regProfileRhsZero` fills that slot as it stands, so the absence is bookkeeping and
  not mathematics — recorded here because a reader comparing the two grades will notice that the
  graded chain discharges both its family and its global theorem and the order-`0` chain discharges
  only the latter.

## P22 item A1: two conjuncts added 2026-08-29, and a blueprint route corrected

Item A1 of `_formalization/p22_globaldata_construction.blueprint.md` adds the **graded** equation
`HasDerivAt (fun s => momentOf (glue c) s beta k eta) (regProfileRhs eps W f0 t
(momentOf (glue c) t) beta k eta) t` and the pointwise Gevrey envelope to the two `GlobalData13`
discharges, so that `Limit.RegProfileSolution` becomes constructible at the glued field
(`Limit/GlobalData/Solution.lean`). Both are conjuncts added to a conclusion — strengthenings, with
no hypothesis moved.

**The blueprint's route was one theorem short.** It named the chain
`Gevrey/FieldsGlobalHi.lean`'s bridge and headline, then this file's discharges 3 and 4. Discharge 4
does **not** route through that headline: its parent is
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev`, whose bridge
`Limit.globalData13_solution_fields_glued_of_family_gev` lives in `Gevrey/ClosureGlobalHi.lean`.
Discharge 3 forwards the two conjuncts verbatim; **discharge 4 derives them here**, from
`Limit.momentOf_glue_solves_of_family` (added in `Gevrey/FieldsGlobalHi.lean` for exactly this) and
`Limit.gevBound_momentOf_glue_graded` (landed in `Gevrey/ClosureGlobalHi.lean`), on the family it
already exhibits. One call each; no proof duplicated and no estimate repeated, and
`Gevrey/ClosureGlobalHi.lean` is untouched.

**The two Gevrey clauses are not the same proposition.** Discharge 3's is at the uniform `Ghat` its
antecedent `hgradgev` hands it outright; discharge 4's is at the `tau`-graded
`Limit.gevFamilyConst … tau …` read at the covering horizon's slice of `Limit.barrierHi`. Neither
implies the other, and the graded one is what the three `GlobalData13` consumers actually spend.

## Downstream users

- `Limit/GlobalData/Solution.lean` (P22 Layer A) consumes discharge 4, including both conjuncts
  added by item A1, to construct the repository's first `Limit.RegProfileSolution`.
- `Limit/Forcing/TraceR.lean` consumes discharge 4's three `GlobalData13` clauses in
  `traceR_of_globalData13_clauses`. Item A1's eighth conjunct lengthened the tuple it destructures,
  so its `obtain` pattern gained one `-`; that is the only edit item A1 forced outside the two files
  it touched, and it changes no statement.
- Otherwise none inside the repository — these are headlines. The natural consumers are the
  P20b/P22 assembly layers, which today instantiate the barrier-conditional parents.

## Deferred tasks

- The Gevrey conditionality is what is left after this module, and it is **not** a barrier
  obligation. Discharge 3 keeps `hgradgev`, an assumption about the *constructed* solution's Gevrey
  envelope; `MATH-P20-gevrey-upgrade` is **closed** and explains why `hgradgev` itself is not
  attainable and why the P20b Tier-3 route proves the time-graded envelope at
  `Limit.gevUpgradeRadius Pp tau` instead. Discharge 4 is that route's endpoint: it replaces
  `hgradgev` by `Limit.GevData`, whose mode-uniform datum half is the residual narrowing recorded
  on its row above.
- `MATH-P20-barrier-q0-threshold` — **binds all four**, and gains four consumers here. The parents
  assume only `0 <= q0`; these theorems assume `(d : R) < q0`, so they do not fill the parents'
  slots at an arbitrary `q0` chosen below the threshold.
- `MATH-P08-Wreal`, `MATH-P20-envelope-not-xlow`, `DEC-P20-graded-order0-clamp`,
  `DEC-P20-graded-barrier-hyp-placement`, `DEC-P20-barrier-horizon-uniform` — all bind, all
  inherited, none introduced here.
- **`HYG-P22-closureglobalhi-conjuncts`** — filed at the P22 item A1 landing. The two conjuncts are
  on this file's two `GlobalData13` discharges and on `Gevrey/FieldsGlobalHi.lean`'s bridge and
  headline, but **not** on `Gevrey/ClosureGlobalHi.lean`'s
  `globalData13_solution_fields_glued_of_family_gev` and
  `exists_globalData13_solution_fields_glued_of_barrierHi_gev`, which this pass was scoped not to
  touch. A consumer reaching for the `_gev` *bridge* rather than for discharge 4 gets the older,
  weaker conclusion and must rederive; the fix is a signature edit to two theorems with no proof
  content. **Restated 2026-08-30 and still open.** P23 item G1 added a *third* conjunct to this
  branch — the radius-free graded Gevrey envelope — and carried it on the bridge and forwarded it,
  rather than rederiving it here. So the fix's price is no longer an estimate: it is exactly what
  G1 did for the third conjunct. The first two remain absent from the bridge.
- `HYG-axioms-audit-hard-cap` — the four theorems above are not in `Meta/AxiomsAudit.lean`. Adding
  their `#print axioms` lines is owed and was deliberately not done in the landing commit, because
  that file is already over `check_file_sizes.py`'s hard cap and the entry's priced route is the
  split, not four more lines.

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
