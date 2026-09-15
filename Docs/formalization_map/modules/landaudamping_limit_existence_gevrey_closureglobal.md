---
module_path: LandauDamping/Limit/Existence/Gevrey/ClosureGlobal.lean
import_path: LandauDamping.Limit.Existence.Gevrey.ClosureGlobal
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P10-D-duhamel
    declaration: gevBound_momentOf_of_duhamel
    source: p10-density-volterra-reduction
    status: partial
    divergence: "The label's Duhamel identity is taken as a HYPOTHESIS (`hduh`) rather than derived
      from a solution; the conclusion is a Gevrey-envelope inequality read off that hypothesized
      identity by the triangle inequality, not the identity itself. Same species of divergence as
      the landed `Limit.picardLimitZero_duhamel` row (`landaudamping_limit_existence_
      localexistence.md`) and `Limit.momentOf_picardLimitZero_hasDerivAt`'s
      (`landaudamping_limit_existence_momenteqn.md`)."
  - label: eq:P10-D-duhamel
    declaration: gevBound_momentOf_family
    source: p10-density-volterra-reduction
    status: partial
    divergence: "As `gevBound_momentOf_of_duhamel` above, specialized to the exhausting family's own
      hypothesized (landed, not re-derived here) Duhamel conjunct `hfduh`, at every truncated
      multi-index and every family member's own horizon `[-(n:R), n]`."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - gevrey
  - envelope
  - moment-hierarchy
  - continuation
---

# `LandauDamping/Limit/Existence/Gevrey/ClosureGlobal.lean`

P20b **Tier 3, File 1** — the Gevrey envelope of the **graded exhausting family**, and of the glued
global field it defines. Blueprint items T3-1 through T3-6 of
`_formalization/p20b_gevrey_exhausting_family.blueprint.md`. This module is the unconditional
sibling of `Gevrey/Closure.lean`: it re-states that module's two a-posteriori Gevrey estimates at
**flat** hypotheses instead of at a `Limit.PicardSetupHi`, and then runs them on the family
`Limit.exists_family_regProfileHiSolution` constructs.

## Main definitions

- `gevFamilyConst` — the **order-uniform** Gevrey constant of the exhausting family, at radius
  `lam'`, absolute horizon `T` and time `t`:
  `Ghat(t) = sum_{|alpha| <= floor m} (G_in + |t| . C_gev(T, alpha))`. A `Finset.sum` over the
  truncated range, because `Limit.S3RegX_gevrey_of_gevBound` needs one constant for every `alpha`
  (its own constant carries a `#{|alpha| <= floor m}` factor) while the other two consumers do not.

## Main theorems

- `gevBound_regProfileRhs_of_envBound` — **T3-1**, the Duhamel integrand's Gevrey envelope at order
  `alpha` off flat data. The de-bundled `Limit.gevBound_regProfileRhs_momentOf`: the
  `Limit.PicardSetupHi` disappears, its five uses becoming `hε`/`hq0`/`hCW`/`hgam`/`hW`, the
  budget's monotonicity and nonnegativity becoming `hBmono`/`hBnn`, and window membership becoming
  a direct `|u| <= T`.
- `gevBound_momentOf_of_duhamel` — **T3-2**, the Gevrey read-off of a **hypothesized** Duhamel
  identity, at an arbitrary base time `t0` and on an arbitrary `Set.OrdConnected` set `J`:
  `Gev_{lam'}(a_alpha(t)) <= G_d + |t - t0| . C_gev(T, alpha)`. The landed
  `Limit.gevBound_momentOf_picardLimitZero` with the datum's envelope and the identity freed into
  hypotheses.
- `gevBound_momentOf_family` — **T3-3**, T3-2 at `J := Set.Icc (-(n:R)) n`, `t0 := 0`,
  `T := (n:R)`, on the graded exhausting family. Its `hfenv`/`hfduh` are the second and fifth
  conjuncts of `Limit.exists_family_regProfileHiSolution`, verbatim.
- `gevFamilyConst_nonneg` — T3-4's positivity lemma, `Finset.sum_nonneg` over
  `gevRhsConst_nonneg`/`gevGradConst_nonneg`.
- `gevBound_momentOf_family_uniform` — **T3-5**, T3-3 with **one** constant for every truncated
  order, by `Limit.GevBound.mono` against `Finset.single_le_sum`.
- `gevBound_momentOf_glue` — **T3-6**, the same bound at the glued global field `Limit.glue c`, at
  every `tau >= 0` and at the radius `Limit.gevUpgradeRadius Pp tau` the three `GlobalData13`
  consumers actually use. Three lines, because `Limit.momentOf_glue` is definitional.

## Mathematical role

**There is no stitch and no induction in this module, and that is the packet's structural finding.**
Tier 2 (`Limit/Existence/ExtendHi.lean`, `ContinuationHi.lean`) had to build the family step by step
because the *polynomial* class is produced by a Picard contraction that closes only on a window of
radius `r <= 1`. The Gevrey envelope is not produced by a contraction at all:
`Limit.gevBound_regProfileRhs` takes the solution **only** through polynomial `EnvBound`s, and its
single Gevrey input is the equilibrium gradient's, which is fixed data and never changes. So the
estimate is an affine triangle-inequality read-off along the Duhamel identity,

    Gev_{lam'}(a_alpha(t)) <= Gev_{lam'}(g^in_alpha)
                                 + |t - t0| . sup_{u in I(t0,t)} Gev_{lam'}(RHS(u)) ,

valid on **whatever interval the Duhamel identity is given on**. Tier 2's family already carries a
Duhamel identity **based at `0` on all of `[-n, n]`** — not on a radius-`r` window — so the estimate
applies in one shot at `t0 := 0`, `T := (n:R)`, per family member. No Gevrey restart datum at a
junction, no radius-loss cascade across steps, no Gevrey analogue of `Limit.regIterHi_stitch`.

The `{J}` / `Set.OrdConnected` abstraction in T3-2 exists so that one statement serves both the
local window `[t0 - r, t0 + r]` and the family window `[-n, n]`;
`Set.OrdConnected.uIoc_subset` is what turns `t0, t in J` into `Set.uIoc t0 t subset J`.

## Constants, and what they are uniform in

The delivered constant is an explicit **function of time** (and, through `T := (n:R)`, of the
horizon), bound outside the three things it must be uniform in: the order `alpha`, the mode `k` and
the frequency `eta`. There is no `forall x, exists C` anywhere in this module. Growth in `|t|` and
in the absolute horizon is what the mathematics says — this is a regularity-**propagation**
statement, not a decay statement — and it is what the consumers accept, since
`Limit.S3RegX_gevrey_of_gevBound`, `Limit.integrable_gevrey_of_gevBound` and
`Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` each bind their constant implicitly and are
invoked at a single fixed `tau`.

**Only one uniformity is genuinely required, and T3-4/T3-5 deliver it.**
`S3RegX_gevrey_of_gevBound` asks for one constant across the whole truncated range because
`gevAbsWeightedDerivConst` carries a cardinality factor over it. The range is a `Finset`, so this is
a sum of nonnegatives, not analysis. The asymmetry against the other two consumers is documented at
`Gevrey/Fields.lean` and is inherited, not introduced here.

## The radius

Every statement here is proved at **every** `0 <= lam' < Pp.lam1` and committed to none, exactly as
`Gevrey/Closure.lean` does; only `gevBound_momentOf_glue` instantiates, at
`Limit.gevUpgradeRadius Pp tau = (3 . Pp.lam1 + lam Pp tau)/4`. The full radius `Pp.lam1` is
**unattainable**: `Limit.gradVCoeff f0 alpha j` carries a degree-one factor `eta_j` that a
`Limit.GevBound` has no polynomial order to spend on, so it is paid for with radius at the explicit
cost `((1/s)/(lam1 - lam'))^{1/s} e^{-1/s}` — `Limit.gevGradConst`, which is division-by-zero junk
at `lam' = lam1`. The narrowing is pre-approved and recorded on
`DEC-P20b-gevrey-gradient-radius`; the Tier-3 blueprint establishes (§1.3) that
`gevUpgradeRadius Pp tau` is exactly the radius every consumer uses, so it costs nothing downstream.

## Interval and regime

Every `d`; every `0 < eps`, `0 <= q0`, `C_W > 0`, `gamma >= 1`; the truncated multi-index range
`multiIndexLeDeg d floor(Pp.m)` on which `Limit.GevData` states the data's envelopes; the Gevrey
exponent is `Pp.s`, which `LDParameters` pins to `(1/3, 1]`. T3-1 and T3-2 carry **no base time
and no window** — an arbitrary `T` with `|u| <= T`, and an arbitrary order-connected set. T3-3/T3-5
are on each family member's own horizon `Set.Icc (-(n:R)) n`; T3-6 is at every `tau >= 0`, which is
where `LandauDamping.lam_lt_lam1` holds.

## Compatibility notes

- **Nothing landed was edited.** This module is strictly additive; `Gevrey/Closure.lean`,
  `Gevrey/FieldsGlobal.lean`, `Gevrey/FieldsGlobalHi.lean` and `Limit/Existence/ContinuationHi.lean`
  are all consumed at their landed signatures. The one edit outside the new file is its `import`
  line in `LandauDamping/All.lean`.
- **All six blueprint signatures probe-elaborated clean before any proof effort**
  (`run_acceleration.md` §2), against the *current* signatures of `Limit.gevBound_regProfileRhs`,
  `Limit.gevBound_intervalIntegral` and `Limit.gevBound_gradVCoeff_total` read side by side (§8.1).
  **No signature defect was found and nothing had to be corrected** — unlike Tier 2, where two
  blueprint statements needed repair.
- **T3-2's `{J}` / `Set.OrdConnected` abstraction was kept**, not replaced by the branch note's
  fallback of stating the item twice at concrete intervals. It elaborated on the first probe, so the
  ~35 duplicated lines were not spent. The blueprint's own instruction was to decide this by
  probe-elaboration rather than by argument.
- **This page carries `alignment:` rows for `eq:P10-D-duhamel` where
  `landaudamping_limit_existence_gevrey_closure.md` deliberately carries none.** That is not a
  contradiction: the Part-B blueprint's items 50 and 51 carry `label: —`, while the Tier-3
  blueprint assigns `label: eq:P10-D-duhamel` explicitly to T3-2 and T3-3. The label is already
  claimed on seven other pages, so a shared label is the norm here, not a duplicate row.
- **Corrected 2026-08-28, at the Tier-3 audit's one blocking finding.** Both rows above originally
  read `status: proved`, transcribing the Tier-3 blueprint's own `faithfulness: exact` verdict for
  T3-2/T3-3. That verdict was wrong: `eq:P10-D-duhamel` is the Duhamel *identity*, and both
  declarations *take* it as a hypothesis (`hduh`/`hfduh`) rather than deriving it, concluding a
  Gevrey inequality instead — exactly the divergence this repo's own convention already marks
  `partial` on `Limit.picardLimitZero_duhamel` and `Limit.momentOf_picardLimitZero_hasDerivAt`.
  Re-statused to `partial` with that divergence recorded on each row; no `.lean` changed.
- **The four helper declarations carry no rows.** `gevBound_regProfileRhs_of_envBound` is the
  de-bundled form of a labelled theorem's helper, `gevFamilyConst`/`gevFamilyConst_nonneg` are a
  constant and its positivity lemma, and `gevBound_momentOf_family_uniform` /
  `gevBound_momentOf_glue` are constant-uniformization and a definitional transport — none makes a
  new source claim, the same standing `Limit.momentOf_glue` has on
  `landaudamping_limit_existence_gevrey_fieldsglobal.md`.
- **`Gevrey/Radius.lean` is not imported**, following `Gevrey/Closure.lean`: the radius is a
  parameter of these statements, not a commitment of them. It arrives transitively through
  `Gevrey/Weighted.lean` only because `gevBound_momentOf_glue` instantiates.

## Inherited conditionality

`Limit.GevData d Pp Gf0 Gin f0 f_in` is an input to everything here, exactly as it is to every
landed Part-B theorem, and it is a statement about the **equilibrium and the datum**, not about the
constructed solution. Its own disclosed narrowing transfers verbatim: the datum's Gevrey envelope is
assumed **mode-uniform**, while `Limit.InitialClass.hbddin` supplies it only mode by mode
(`Gevrey/Envelope.lean`, blueprint item 44). Likewise `Limit.MomentData` is the standing data
bundle. **Neither the graded a-priori barrier `hbarrierHi` (`MATH-P20-apriori-barrier`) nor any
assumption about the constructed field appears in this module** — the family enters only through
`hfenv` and `hfduh`, which are hypotheses about a given `c` here and are discharged by construction
by whoever supplies `Limit.exists_family_regProfileHiSolution`'s output.

## Downstream users

Tier 3, File 2 (T3-7 through T3-9): `gevBound_momentOf_glue` is what supplies the `hgev` that
`Limit.globalData13_solution_fields_glued`'s proof actually consumes, in place of the over-strong
`hgradgev` that theorem currently hypothesizes (`MATH-P20-gevrey-upgrade`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`hgradgev` is not discharged by this file, and cannot be as literally written.** That
  hypothesis asks for one constant uniform in `n`, `t` and `alpha` at the **full** radius
  `Pp.lam1`; both are stronger than its own consumer's proof spends, and both are unattainable from
  the landed machinery (the constant is affine in the elapsed time and grows with the absolute
  horizon; the radius is junk at `lam1`). What this file proves is the **time-graded envelope at
  `Limit.gevUpgradeRadius Pp tau`** that branch (F-iii)'s proof actually consumes. Wiring that into
  branch (F-iii) is Tier 3 File 2's job (T3-7/T3-8/T3-9), and only that landing closes
  `MATH-P20-gevrey-upgrade`.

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
