---
module_path: LandauDamping/Limit/Existence/Gevrey/ClosureGlobalHi.lean
import_path: LandauDamping.Limit.Existence.Gevrey.ClosureGlobalHi
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: globalData13_solution_fields_glued_of_family_gev
    status: partial
    divergence: "As `Limit.globalData13_solution_fields_glued_of_gevBound` minus its Gevrey
      hypothesis and with the order-`0` envelope clause graded through the covering horizon
      (`EnvBound q0 (B (glueIndex t) 0)` rather than a single real `B 0`). The `Set.Ici 0` form
      carries the barrier and exhausting-family hypotheses of
      `Limit.exists_global_regProfileRhsZeroSolution` (here supplied as the six conjuncts of
      `Limit.exists_family_regProfileHiSolution`, so unproved only in the barrier), and the three
      `GlobalData13` clauses hold at the Gevrey radius `Limit.gevUpgradeRadius Pp tau` rather than
      at `Pp.lam1`, under `Limit.GevData`'s mode-uniform Gevrey envelopes on the equilibrium and the
      datum, whose datum half `Limit.InitialClass.hbddin` supplies only mode by mode. Strictly
      stronger than the landed `Limit.globalData13_solution_fields_glued_of_family`, which it
      otherwise mirrors."
  - label: prop:P00-continuation
    declaration: exists_globalData13_solution_fields_glued_of_barrierHi_gev
    status: partial
    divergence: "The bi-graded a-priori barrier `hbarrierHi` (`MATH-P20-apriori-barrier`, in its
      graded restatement -- a barrier `B : R -> N -> R` read at the horizon and at the total
      velocity-moment order, monotone in each slot, on graded Duhamel-from-`0` solutions with smooth
      velocity fibres, an interval-integrable graded right-hand side and some a-priori graded
      envelope on the window) is a hypothesis rather than
      a theorem, and the three `GlobalData13` clauses hold
      at every `Pp` for which the equilibrium and datum carry `Limit.GevData`'s mode-uniform Gevrey
      envelopes, whose datum half `Limit.InitialClass.hbddin` supplies only mode by mode. The
      label's `T_eps^max = infinity` conclusion is delivered in the pointwise weighted envelope on
      the coefficient carrier rather than in `X_*`, at the covering horizon's constant
      `B (glueIndex t) 0` rather than at one constant for all time. No hypothesis about the
      constructed solution survives."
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

# `LandauDamping/Limit/Existence/Gevrey/ClosureGlobalHi.lean`

P20b **Tier 3, File 2** — GATE P20b-F branch (F-iii) with **no Gevrey hypothesis left**. Blueprint
items T3-8 and T3-9 of `_formalization/p20b_gevrey_exhausting_family.blueprint.md`. This module is
to `Gevrey/ClosureGlobal.lean` what `Gevrey/FieldsGlobalHi.lean` is to `Gevrey/FieldsGlobal.lean`:
the wiring step that runs the estimate chain on the family `Limit.exists_family_regProfileHiSolution`
constructs, and hands the result to the assembly.

## Main theorems

- `gevBound_momentOf_glue_graded_at` — **P23 item G1**, the same read-off at an *arbitrary*
  admissible radius `0 <= lam' < Pp.lam1`. The chain underneath
  (`Limit.gevBound_momentOf_of_duhamel`, `Limit.GevBound.mono_radius`) never mentions
  `Limit.gevUpgradeRadius`, which entered the landed statement at exactly three places (`hlam0`,
  `hlt`, and the datum envelope's radius drop), so freeing it into a bound variable is a strict
  generalization with no new proof line. It is what makes a *window-uniform* Gevrey envelope
  possible at all: `Limit.gevUpgradeRadius Pp tau` moves with `tau`, so the landed envelope sits at
  a different radius at every time and no single `Limit.GevBound` covers an interval of times until
  the radius is freed. See `Limit.gevWindow_of_solution` (`Limit/GlobalData/GevWindow.lean`).
- `gevBound_momentOf_glue_graded` — the graded twin of `Limit.gevBound_momentOf_glue`, at a
  **bi-graded** barrier `B : R -> N -> R`. The landed lemma binds one `B : N -> R` and asks for the
  family's envelope at that same `B` at *every* horizon; the graded family supplies
  `B (n : R) (sum beta)`, a different order-graded function at each `n`, so it has no instantiation
  here. This is the same composition run at the single horizon it needs, `n := glueIndex tau`,
  straight off `Limit.gevBound_momentOf_of_duhamel` (which binds its `B` and its
  monotonicity/nonnegativity independently of `Limit.MomentData`), then uniformized over the
  truncated order range by `Finset.single_le_sum` exactly as
  `Limit.gevBound_momentOf_family_uniform` does. **Since 2026-08-30 (P23 item G1) it is the
  instance of `gevBound_momentOf_glue_graded_at` at `lam' := gevUpgradeRadius Pp tau`** and carries
  no proof of its own; its statement is character for character what it was.
- `globalData13_solution_fields_glued_of_family_gev` — **T3-8**, the bridge. Mirrors
  `Limit.globalData13_solution_fields_glued_of_family` hypothesis for hypothesis — the same six
  conjuncts of `Limit.exists_family_regProfileHiSolution` and the same standing
  `Limit.MomentData` — with `hgradgev` replaced by the **data** bundle `Limit.GevData`. The
  order-`0` plumbing (`hbarrier`, `hzero`, `hcont`, `hint`, `hduh`, `heqn` read off the
  family at `beta = 0` through `Limit.momentOf_zero`, `Limit.regProfileRhs_zero_eq` and
  `Limit.MomentData.sum_zero_multiIndex`, plus `Limit.exists_stepFamily_all_radii` feeding
  `Limit.glue_coherent_of_unique_graded` and `Limit.glue_solves`) is that theorem's, character for
  character; the Gevrey clause comes from `gevBound_momentOf_glue_graded` at the constant
  `Ghat(tau) = gevFamilyConst d heps Pp (gevUpgradeRadius Pp tau) (glueIndex tau) C_W
  (B (glueIndex tau) 0) Gf0 Gin tau (B (glueIndex tau))`.
- `exists_globalData13_solution_fields_glued_of_barrierHi_gev` — **T3-9, the packet's headline.**
  Run `Limit.exists_family_regProfileHiSolution` off `hbarrierHi`, then close with the bridge. Its
  surviving hypotheses are the bi-graded a-priori barrier and the two standing data bundles, and
  nothing else.

## A radius-free fourth conclusion (added 2026-08-30, P23 item G1)

Both `globalData13_solution_fields_glued_of_family_gev` and
`exists_globalData13_solution_fields_glued_of_barrierHi_gev` now carry, as a **fourth** clause
alongside the three `GlobalData13` ones,

    forall lam', 0 <= lam' -> lam' < Pp.lam1 -> forall tau in Set.Ici 0, forall alpha in
      multiIndexLeDeg d floor(Pp.m), GevBound lam' Pp.s (gevFamilyConst ... lam' ... tau ...)
        (momentOf (glue c) tau alpha)

read straight off `gevBound_momentOf_glue_graded_at`. **No hypothesis moved** and the three landed
clauses are character for character unchanged, so both theorems are strictly stronger than they
were and both `alignment:` divergences above still say exactly what is narrower. The clause is
carried rather than left to the caller because its consumer needs it at a radius chosen *after* the
horizon is known, and recovering it downstream would mean re-running the whole estimate chain.

## The barrier is bi-graded (regraded 2026-08-28)

GATE P20-A branch (A-i) and GATE P20-C branch (C-i), executed for
`Limit/Existence/{ExtendHi,ContinuationHi}.lean` on 2026-08-28 and consumed here in the same day's
follow-up that closed `DEC-P20-gevrey-chain-red-build`. Three things moved, all inherited: the
barrier is `B : R -> N -> R` monotone in each slot (`hBorder`, `hBhorizon`); the datum's budget
`Sin : N -> R` is a separate object bridged by `hSinB`; and `hbarrierHi`'s quantified `w` carries
smooth velocity fibres and interval-integrability of the graded right-hand side.

**What that does to this module's own conclusions.** Both T3-8's and T3-9's order-`0` envelope
clause moves from `EnvBound q0 (B 0) (glue c t)` to `EnvBound q0 (B (glueIndex t) 0) (glue c t)` —
the barrier at the least integer horizon covering `t`. That is a genuine change in what is
concluded, and it is the point of the gate: the horizon-uniform form asserted a global-in-time
invariant ball the source does not claim. No other clause moves. The Gevrey constant additionally
reads the barrier at that same horizon, `(B (glueIndex tau) 0)` and `(B (glueIndex tau))` where it
read `(B 0)` and `B`, which is bookkeeping, not a change in the proposition's shape. See
`DEC-P20-barrier-horizon-uniform`, `DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-gevrey-chain-red-build`.

**Two landed declarations have no instantiation at the bi-graded barrier**, and both are replaced
in-file rather than edited upstream: `Limit.gevBound_momentOf_glue` (see
`gevBound_momentOf_glue_graded` above) and `Limit.globalData13_solution_fields_glued_of_gevBound`,
which binds a single real `B` before the horizon in both its `hbarrier` hypothesis and its envelope
conclusion. The bridge therefore assembles the seven clauses directly, exactly as
`Limit.globalData13_solution_fields_glued_of_family` now does.

## A fourth conjunct on `hbarrierHi` (mirrored 2026-08-29), and it moves nothing

GATE P20-C branch (C-i'), graded form, executed for `Limit/Existence/{ExtendHi,ContinuationHi}.lean`
earlier the same day and mirrored here. `hbarrierHi`'s quantified `w` now additionally carries an
a-priori graded envelope on the window --
`exists S : N -> R, forall t in [-sigma, sigma], forall beta, EnvBound q0 (S (sum beta))
(momentOf w t beta)` -- with `S` existentially bound and **absent from the barrier's conclusion**.
It is the graded transcription of the source's standing `f_eps in C([0,T]; X_*)`, and it is
inherited verbatim from `Limit.exists_global_regProfileHiSolution_of_barrier`; nothing about it
originates here.

**Unlike the 2026-08-28 regrading, this one changed no proof line and moved no conclusion.** Only
T3-9 carries `hbarrierHi` at all, it applies it **zero** times -- it forwards it verbatim into
`Limit.exists_family_regProfileHiSolution` -- so mirroring the conjunct was a pure signature edit,
verified by building the file rather than predicted. T3-8 and `gevBound_momentOf_glue_graded` never
mention the barrier hypothesis and were not touched. One further conjunct on a hypothesis is a
strict weakening of that hypothesis, so
`exists_globalData13_solution_fields_glued_of_barrierHi_gev` is strictly **stronger** than it was
and every clause of its conclusion is character for character unchanged. See
`DEC-P20-barrier-local-boundedness-graded` and `DEC-P20-gevrey-chain-red-build-2` (closed by this
landing).

## Mathematical role

`Gevrey/FieldsGlobalHi.lean` discharges **eight** of `Limit.globalData13_solution_fields_glued`'s
nine hypotheses and carries the ninth, `hgradgev`, unproved. Here the ninth is discharged too. The
last conjunct of the headline moves from

    forall Pp Ghat, hgradgev(Pp, Ghat) -> (three GlobalData13 clauses)

— an unproved assumption **about the constructed solution** — to

    forall Pp Gf0 Gin, GevData d Pp Gf0 Gin f0 f_in -> (three GlobalData13 clauses)

— the standing data bundle Part B assumes everywhere, about `f0` and `f_in` alone. That move is the
whole content of Tier 3.

**Why no construction is needed at this level.** The Gevrey envelope is not produced by a
contraction: `Limit.gevBound_regProfileRhs` takes the solution only through *polynomial* envelopes,
its one Gevrey input being the fixed equilibrium gradient's. So the estimate is an affine
triangle-inequality read-off along the Duhamel identity, valid on whatever interval that identity is
given on — and Tier 2's family already carries one based at `0` on all of `[-n, n]`. See
`Gevrey/ClosureGlobal.lean`'s page for the estimate chain itself.

## What was proved is **not** `hgradgev`

`hgradgev` asks for one constant, uniform in the horizon, the time and the order, at the **full**
radius `Pp.lam1`. That proposition is not attainable from the landed machinery and is strictly
stronger than branch (F-iii)'s own proof consumes, in two independent ways:

- **Radius.** `Limit.gevGradConst Pp.s Pp.lam1 lam' ...` is division-by-zero junk at
  `lam' = Pp.lam1`: a `Limit.GevBound` has no polynomial order to spend on `Limit.gradVCoeff`'s
  degree-one factor `eta_j`, so it pays with radius (`DEC-P20b-gevrey-gradient-radius`).
- **Constant.** The landed estimate is `G_in + |t - t0| . C_gev(T, alpha)` — affine in the elapsed
  time, with `C_gev` growing in the absolute horizon. Nothing here proves decay and nothing should:
  this is a regularity-**propagation** statement.

What is proved is the **time-graded envelope at `Limit.gevUpgradeRadius Pp tau`** that the three
`GlobalData13` consumers actually read, and the demonstration that the two forms are
interchangeable at every consumer is `Limit.globalData13_solution_fields_glued_of_gevBound`
(`Gevrey/FieldsGlobal.lean`) itself: `Limit.S3RegX_gevrey_of_gevBound`,
`Limit.integrable_gevrey_of_gevBound` and `Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` each
bind `{Ghat : R}` implicitly and are each invoked at one fixed `tau`, so a `tau`-dependent constant
composes with all three unchanged. The one genuine uniformity that **is** required — one constant
for every `alpha` in `multiIndexLeDeg d floor(Pp.m)`, because
`Limit.S3RegX_gevrey_of_gevBound`'s own constant carries a cardinality factor over that range — is
delivered by `Limit.gevFamilyConst`'s `Finset.sum`.

## Why `GevData` is quantified inside the existential

For the same reason `Gevrey/FieldsGlobalHi.lean` gives for `hgradgev`: it is parameterized by `Pp`,
and the family does not depend on `Pp`, so quantifying inside keeps the theorem usable at every
parameter tuple from one invocation. **Unlike `hgradgev`, `Limit.GevData` is not a statement about
the constructed family** — it is a statement about `f0` and `f_in`, both bound outside — so this is
a spelling choice, not a forced shape, and it is not what makes the theorem conditional.

## Interval and regime

All of `R` for the family's six conjuncts and for the four solution clauses; `Set.Ici (0 : R)` for
the three `GlobalData13` clauses, inherited verbatim from
`Limit.globalData13_solution_fields_glued`. Every `d`, every `0 < eps`, every `0 <= q0`, every `W`
with `C_W > 0` and `gamma >= 1`, every datum and equilibrium admitted by
`Limit.MomentData d q0 Sf0 Sin f0 f_in` — whose own budget `Sin` lies inside the barrier at every
nonnegative horizon (`hSinB`) — and `Limit.GevData d Pp Gf0 Gin f0 f_in`; the truncated
multi-index range `multiIndexLeDeg d floor(Pp.m)`; the weight
`sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s`; the Gevrey radius
`Limit.gevUpgradeRadius Pp tau = (3 . Pp.lam1 + lam Pp tau) / 4`, strictly below `Pp.lam1`.

## Inherited conditionality, in full

1. **`hbarrierHi`, the bi-graded a-priori barrier.** A hypothesis, not a theorem
   (`MATH-P20-apriori-barrier`), inherited verbatim from
   `Limit.exists_globalData13_solution_fields_glued_of_barrierHi` and from order-`0` Part C before
   it. This module neither strengthens nor weakens it.
2. **`Limit.GevData`'s mode-uniformity.** The datum's Gevrey envelope is assumed mode-uniform,
   while `Limit.InitialClass.hbddin` supplies it only mode by mode
   (`Gevrey/Envelope.lean`, item 44). Inherited unchanged; it is a statement about the equilibrium
   and the datum, not about the constructed solution.

Nothing else is assumed. In particular nothing about the constructed solution's Gevrey regularity,
which is what Tier 3 proves.

## Compatibility notes

- **Deviation from the blueprint's printed T3-9 conclusion, in the strengthening direction.** The
  blueprint's §3 printout of T3-9 lists five conjuncts before the `GevData` implication, omitting
  the family's `IntervalIntegrable` and `HasDerivAt` conjuncts (its own sketch line matches that
  five-tuple). The landed theorem carries **all six**, exactly as the sibling
  `Limit.exists_globalData13_solution_fields_glued_of_barrierHi` does, since
  `Limit.exists_family_regProfileHiSolution` supplies them and dropping them would make the Tier-3
  headline gratuitously weaker than the Tier-2 conditional one it replaces. Disclosed here rather
  than absorbed silently.
- **`GlobalData13` is not constructed here.** These are the three fields' *propositions* in the
  structure's own spelling, at the glued family — not a `GlobalData13` term.
- **The file name follows the directory's `X` / `XGlobal` / `XGlobalHi` convention**
  (`Closure` -> `ClosureGlobal` -> `ClosureGlobalHi`, mirroring `Fields` -> `FieldsGlobal` ->
  `FieldsGlobalHi`), where the `Hi` suffix marks the module that consumes the graded family of
  `Existence/ContinuationHi.lean`.

## Downstream users

- `Limit/Existence/Barrier/UnconditionalHi.lean` and `Limit/GlobalData/Solution.lean` forward the
  radius-free clause; `Limit/GlobalData/GevWindow.lean` (P23 items G2/G2') consumes it as its
  `hgrad` hypothesis and is the reason it exists.

The consumer is whichever packet assembles a `GlobalData13`; this module is the
unconditional-in-the-Gevrey-hypothesis input it should take, in preference to
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi`, which remains landed as the
conditional sibling.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`hbarrierHi` is not discharged and is out of scope here** — `MATH-P20-apriori-barrier`,
  bi-graded restatement. It is the one substantive open obligation this module's headline carries.
- **The bi-graded regrading is complete for this module** and `DEC-P20-gevrey-chain-red-build` is
  closed by it.
- **The GATE P20-C(C-i') conjunct is mirrored here and `DEC-P20-gevrey-chain-red-build-2` is closed
  by it.** `DEC-P20-barrier-local-boundedness-graded` stays open, but nothing it now tracks is owed
  by this page: what it tracks is the graded a-priori barrier *estimate* (the P20 blueprint's
  unwritten items 12-20), which lives upstream in `Limit/Existence/`, not in the Gevrey layer.
- **`hgradgev` as literally written remains unproved and is not expected to be provable.** Anyone
  writing "`hgradgev` is now proved" would be writing something false; see the section above.
- **The page reads `partial`, not `production`,** on `check_page_status.py`'s own criterion: the
  repository proves the Gevrey hypothesis for a concrete instance (that is exactly
  `Limit.gevBound_momentOf_glue`), but `hbarrierHi` it does not, and the source discharges the
  a-priori bound rather than assuming it.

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
