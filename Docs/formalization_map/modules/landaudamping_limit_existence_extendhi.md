---
module_path: LandauDamping/Limit/Existence/ExtendHi.lean
import_path: LandauDamping.Limit.Existence.ExtendHi
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P10-D-duhamel
    declaration: momentOf_duhamel_stitch
    source: p10-density-volterra-reduction
    status: partial
    divergence: "The label's Duhamel identity, based at `0`, for the STITCHED field's `beta`-th
      moment at EVERY multi-index (the order-`0` twin `duhamel_stitch` is `alpha = 0` only) on
      `[-(rho + r), rho + r]`. The label states the identity for a single solution on one interval;
      here it is re-established across two junctions, by composing each wing's base-`rho` identity
      with the middle piece's identity at the junction and joining the integrals with
      `intervalIntegral.integral_add_adjacent_intervals`."
  - label: prop:P00-continuation
    declaration: exists_duhamelHi_extend
    status: partial
    divergence: "One continuation STEP of the label, in the pointwise weighted envelope on the
      coefficient carrier rather than in `X_*`, and with the label's a-priori bound taken as a
      hypothesis (`hbarrierHi`, the graded restatement of `MATH-P20-apriori-barrier`) rather
      than proved. Unlike the order-`0` twin `exists_duhamel_extend` it is NOT restricted to
      `alpha = 0` and NOT truncated in `beta`; what is proved is that the graded barrier suffices
      to lengthen a graded solution by one fixed step at each end, at every order at once.
      `hbarrierHi` is asked for only at horizons `sigma <= T`, so its order-graded `B : N -> R` is
      the value at the absolute horizon `T` of the bi-graded barrier the label actually proves
      (`DEC-P20-barrier-horizon-uniform`); the horizon-uniform form was strictly stronger than the
      label. `hbarrierHi` is also asked for only at `w` with SMOOTH velocity fibres and an
      interval-integrable graded right-hand side at every order — regularity the label's
      `X_*`-valued argument has by membership and this carrier's bare pointwise identity did not
      (`DEC-P20-barrier-regularity-hypotheses`) — and, since 2026-08-29, only at `w` carrying SOME
      a-priori graded envelope on the window, `exists S : N -> R, forall t in Icc (-sigma) sigma,
      forall beta, EnvBound q0 (S (sum beta)) (momentOf w t beta)`, with `S` absent from
      the conclusion -- the graded transcription of the label's standing
      `f_eps in C([0,T]; X_*)`, which is a hypothesis of the label and not part of its conclusion
      (`DEC-P20-barrier-local-boundedness-graded`). All three restrictions weaken the hypothesis and
      hence strengthen this declaration; none narrows the label. In the other direction, the
      equilibrium's continuity at every multi-index (`hf0cont`) is now an explicit hypothesis, as
      it is in the order-`0` twin, because the first barrier application needs the graded
      integrability conjunct before the wing setup that used to supply it can be built."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - continuation
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/ExtendHi.lean`

P20b **"Tier 2", File 1** — the graded stitching apparatus, and one step of the graded continuation
induction. Blueprint items Cg1, Cg2, Cg3, Cg5, plus the window-shrinking helper item Cg8 consumes.

## What this module is for

P20a Part C (`Limit/Existence/Extend.lean`, `Limit/Existence/Continuation.lean`) built a **global**,
**order-`0`** existence result for `eq:reg-profile` by stitching local Picard solutions across time,
conditional on the a-priori envelope barrier. P20b Part A built a **graded** (every velocity-moment
order `beta`, with no truncation) **local** Picard theory, base-time general, culminating in
`Limit.exists_regProfileSolutionOn`. This module is the first half of joining the two: the operation
that takes a *graded* solution on `[-rho, rho]` and two *graded* local solutions hung on its ends
and returns **one** graded solution on `[-(rho + r), rho + r]` that still solves the Duhamel
equation from `0` at every `beta`.

## Main theorems

- `RegIterHi.mono_radius` — the graded class shrinks freely in the window radius, at a fixed base
  time. The graded twin of `Limit.RegIterZero.mono_radius`; three `Set.Icc_subset_Icc` restrictions
  and nothing else.
- `regProfileRhs_integral_split` — `int_0^{t1} + int_{t1}^t = int_0^t` at the index-`beta`
  integrand, the step that turns a base-`t1` graded Duhamel identity into a base-`0` one.
- `regIterHi_stitch` — **the stitched field is still in the graded iterate class.** `hsm` and `henv`
  are per-time and per-order; `hlip` is the substantive field, proved by inserting the junction(s)
  lying between `t` and `t'` and using `|t - j| + |j - t'| = |t - t'|`, at each fixed `beta`.
- `momentOf_duhamel_stitch` — **the graded Duhamel identity from `0` survives the stitch**, at every
  `beta`, in three cases (middle / right wing / left wing).
- `exists_duhamelHi_extend` — **one graded extension step**, consuming the graded a-priori barrier
  twice.

## Mathematical role

This is the graded analogue of the apparatus `MATH-P20-basetime-picard` said was missing, and it is
what `GATE P20b-F` branch (F-iii)'s two undischarged graded hypotheses (`hgradsm`, `hgradenv`) are
waiting on. It is infrastructure toward that branch, not a closing move: the exhausting family and
the glued global graded headline are File 2 (`ContinuationHi.lean`, items Cg6–Cg12).

## Three things that are load-bearing and easy to miss

1. **Nothing about the stitch itself is regraded.** `Limit.stitch`, its three unfoldings,
   `Limit.stitch_mem_cases`, `Limit.envBound_sub_trans`, `Limit.envBound_sub_symm` and
   `Limit.window_zero` are reused **verbatim** from the order-`0` file. `stitch` selects among three
   `R -> MixedCoeffField d d` by comparing `t` to `+-rho` and never mentions a multi-index; and
   `Limit.momentOf c t beta` is a functional of the single value `c t`, so a field equality
   `stitch u wm wp rho t = wm t` transports to `momentOf (stitch ...) t beta = momentOf wm t beta`
   **for every `beta` at once**, by `Limit.momentOf_apply` and nothing else. The junction-insertion
   algebra is likewise already generic over `MixedCoeffField d d`, so it is instantiated at
   `x := momentOf u t beta` rather than restated.
2. **The three pieces must share one graded Lipschitz function `L : N -> R`, and they do.**
   `Limit.PicardSetupHi.rhsBound` is `Limit.rhsMomentBound d heps q0 T C_W S0 Sf0 P.budget`, a pure
   function of `(d, eps, q0, r, T, C_W, S0, Sf0, Sin)` — **never of the base time `t0`** — so every
   piece produced by `Limit.exists_picardSetupHi` at one absolute horizon `T` carries the same one.
   That is GATE P20a-A branch (A-i)'s payoff, one grade up; under branch (A-ii) the constant would
   follow the base point and `regIterHi_stitch` would not typecheck as written.
3. **The graded analogue of order-`0`'s ball radius `B + 1` is a FUNCTION, not `B` and not
   `B 0 + 1`.** It is the whole budget `Limit.momentBudget d heps q0 r T C_W (B 0 + 1) Sf0 B`, whose
   value at order `0` is `B 0 + 1` (`Limit.PicardSetupHi.budget_zero`) and which grows with the
   order; the shared Lipschitz function is `Limit.rhsMomentBound d heps q0 T C_W (B 0 + 1) Sf0` of
   that budget. The barrier's second use pulls the stitched field's envelope back from the budget
   down to `B` at every order in **one** application, not one per `beta`.

## Compatibility notes

- `RegIterHi.mono_radius` carries **no** `0 <= r'` hypothesis, matching the landed
  `Limit.RegIterZero.mono_radius`: `Set.Icc_subset_Icc` asks only `r' <= r`. The blueprint's Cg8
  note listed one; dropping an unused hypothesis strengthens the statement and costs no consumer.
- `momentOf_duhamel_stitch` needs the equilibrium's continuity at **every** multi-index
  (`hf0cont : forall gamma m, Continuous (f0 gamma m)`), where the order-`0` `duhamel_stitch` needs
  it only at `0`: the graded integrand's background term reads `Limit.gradVCoeff f0 beta`, which
  sees `f0 beta` and `f0 (beta - e_j)`. The blueprint's Cg3 signature omitted it.
- `exists_duhamelHi_extend` takes **one** equilibrium hypothesis, `hf0cont`. The blueprint's Cg5
  listed `hf0vel`/`hf0sm`/`hf0env`/`hf0mono`/`hBmono`; all five are carried inside the
  `Limit.MomentData` field of the `Limit.PicardSetupHi` that `hstepHi` returns, so dropping them
  strengthens the statement. `hf0cont` used to be read off the same place as `Pp.hdata.hf0contAll`;
  since GATE P20-C it cannot be, because the first barrier application must supply the graded
  integrand's interval-integrability — which needs `hf0cont` — and `Pp` can only be built *after*
  that application has produced the junction datum's envelope. It is therefore explicit, exactly as
  in the order-`0` twin `Limit.exists_duhamel_extend`, and free at the sole call site
  (`Limit.exists_duhamelHi_radius` already builds a base-time-`0` setup for
  `Limit.PicardSetupHi.sin_le_budget`).
- **GATE P20-A branch (A-i) restatement, graded form, disclosed** (2026-08-28).
  `exists_duhamelHi_extend`'s `hbarrierHi` gained the hypothesis `sigma <= T`; the declaration list
  is unchanged. Both applications inside the proof are at `sigma in {rho, rho + r}`, and
  `rho + r <= T`, so the restriction costs nothing here — what it buys is that the hypothesis is
  now derivable from the **bi-graded** barrier `B : R -> N -> R` of
  `Limit/Existence/ContinuationHi.lean` by one `Limit.EnvBound.mono` against horizon monotonicity.
  The unrestricted form asked for one order-graded constant at every horizon, which
  `prop:P00-continuation` does not prove. Restricting a hypothesis strictly strengthens the theorem
  (`DEC-P20-barrier-horizon-uniform`).
- **GATE P20-C branch (C-i) applied, graded form, disclosed** (2026-08-28).
  `exists_duhamelHi_extend`'s `hbarrierHi` gained two further hypotheses on its quantified `w`:
  **smooth** velocity fibres on `[-sigma, sigma]` (the graded class's own `hsm` field, not mere
  continuity — that is what `Limit.RegIterHi` carries and what every moment of `w` is defined
  through), and interval-integrability of `regProfileRhs ... (momentOf w s) beta` from `0` there at
  **every** `beta`. The landed form quantified over an arbitrary `w` with no regularity at all,
  under which the graded Duhamel identity does not even mean what it says — Lean's `int_0^t` is `0`
  on a non-integrable integrand. **Both applications supply both conjuncts for free, and this was
  verified by doing it rather than assumed**: the first use has `hclass` in hand, the second has
  `Limit.regIterHi_stitch`'s output, and in each case `Limit.RegIterHi.hsm` is the first conjunct
  and the class membership feeds `Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf` for
  the second — the same call this module already made inside `momentOf_duhamel_stitch`. The proof
  grew by four `have`s and no new lemma; the only structural change is that
  `Limit.regIterHi_stitch`'s result is now named once instead of being re-elaborated
  (`DEC-P20-barrier-regularity-hypotheses`).
- **GATE P20-C branch (C-i') applied, graded form, disclosed** (2026-08-29).
  `exists_duhamelHi_extend`'s `hbarrierHi` gained a **third** hypothesis on its quantified `w`, in
  the same position (after the two (C-i) conjuncts, before the graded Duhamel identity):
  `exists S : N -> R, forall t in Set.Icc (-sigma) sigma, forall beta, EnvBound q0 (S (sum_j beta_j))
  (momentOf w t beta)`. It is the exact graded mirror of the slot the order-`0` `hbarrier` gained
  the same day, and it is order-graded rather than a single real because the envelope of a
  `beta`-th moment is not the envelope of the field — its shape is fixed by `Limit.RegIterHi.henv`,
  which it reproduces verbatim, not by anticipation. What it is for: the order-`0` experience
  measured that neither (C-i) conjunct supplies it (both are pointwise in `(k, eta)`, so the
  envelope supremum is lower semicontinuous but need not be locally finite, and the openness half of
  the envelope Gronwall's continuous induction has no input), and that without it the barrier is a
  claim about arbitrary functions satisfying an integral identity rather than the label's
  continuation criterion for a solution already in the space. **Free at both applications, verified
  by doing it**: `hclass.henv` at the first use and `Limit.regIterHi_stitch`'s output's `henv` at the
  second, both at `S := Limit.momentBudget d heps q0 r T C_W (B 0 + 1) Sf0 B` — the graded analogue
  of order-`0`'s `B + 1`. Cost: two forwarding `have`s, no new lemma, no other proof line changed
  (`DEC-P20-barrier-local-boundedness-graded`).
- `hbarrierHi`'s hypothesis is quantified `forall t in Icc, forall beta, forall k eta`, matching
  `hduh` and `momentOf_duhamel_stitch`'s conclusion, so that both barrier applications compose
  directly. The blueprint wrote `forall beta, forall t in Icc` in that one slot only.
- `Limit.momentOf_congr_time` — the "a field equality transports every moment" helper — already
  exists in `Limit/Existence/Gevrey/FieldsGlobal.lean`, a module this one neither imports nor is
  imported by, so it could not be reused; the two proofs that need it carry it as a local `have`
  rather than declaring a twin. It belongs in `Limit/Existence/Moments.lean`; moving it is a
  separate, cross-file change, filed as `DEC-P20b-momentof-congr-time-home`.

## Downstream users

`LandauDamping/Limit/Existence/ContinuationHi.lean` (items Cg6–Cg13) — landed, and the only
consumer: it uses `regProfileRhs_integral_split` transitively, `RegIterHi.mono_radius` in
`exists_duhamelHi_on_Icc`, and `exists_duhamelHi_extend` as the step of its radius induction.

## Deferred tasks

`MATH-P20-apriori-barrier` — the barrier is still a hypothesis, now in a bi-graded form
(`hbarrierHi`, graded by horizon and by velocity-moment order, qualified by GATE P20-C's two
regularity conjuncts and by branch (C-i')'s a-priori graded envelope). Discharging the order-`0`
barrier — done, `Limit.barrier_regProfileRhsZero` — does **not** discharge the graded one: that
theorem concludes an envelope for the field itself, i.e. the order-`0` moment only, and says nothing
at any `beta != 0`. The graded estimate is the blueprint's unwritten items 12–20.
`DEC-P20-barrier-horizon-uniform` and `DEC-P20-barrier-regularity-hypotheses` — both gates are now
APPLIED to this file; what remains open on them is the `Limit/Existence/Gevrey/` layer.
`DEC-P20-barrier-local-boundedness-graded` — the SHAPE half is applied to this file (the (C-i')
slot is present and discharged at both applications); what remains is the graded estimate itself.
`DEC-P20b-gevrey-fieldset` — branch (F-iii)'s `hgradsm`/`hgradenv` are not discharged by this file
alone; File 2 (`ContinuationHi.lean`) supplies both, modulo the graded barrier, and `hgradgev` is
out of the blueprint's scope entirely (`MATH-P20-gevrey-upgrade`).
