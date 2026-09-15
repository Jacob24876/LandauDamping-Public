---
module_path: LandauDamping/Limit/Existence/Extend.lean
import_path: LandauDamping.Limit.Existence.Extend
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P10-D-duhamel
    declaration: duhamel_stitch
    status: partial
    source: p10-density-volterra-reduction
    divergence: "The label's Duhamel identity, at the multi-index `alpha = 0` only and based at
      `0`, for the STITCHED field on `[-(rho + r), rho + r]`. The label states the identity for a
      single solution on one interval; here it is re-established across two junctions, by composing
      each wing's base-`rho` identity with the middle piece's identity at the junction and joining
      the integrals with `intervalIntegral.integral_add_adjacent_intervals`."
  - label: prop:P00-continuation
    declaration: exists_duhamel_extend
    status: partial
    divergence: "One continuation STEP of the label, at the multi-index `alpha = 0` only
      (`DEC-P20-moment-construction`), in the pointwise weighted envelope on the coefficient
      carrier rather than in `X_*`, and with the label's a-priori bound taken as a hypothesis
      (`hbarrier`) rather than proved (`MATH-P20-apriori-barrier`). What is proved is that the
      barrier suffices to lengthen a solution by one fixed step at each end. `hbarrier` is asked
      for only at horizons `sigma <= T`, so its single real `B` is the value at the absolute
      horizon `T` of the horizon-graded barrier the label actually proves
      (`DEC-P20-barrier-horizon-uniform`); the unrestricted single-constant form was strictly
      stronger than the label. `hbarrier` is also asked for only at `w` with continuous velocity
      fibres, an interval-integrable right-hand side
      (`DEC-P20-barrier-regularity-hypotheses`) and some a-priori envelope bound on the window
      (`DEC-P20-barrier-local-boundedness`) — regularity the label's `X_*`-valued
      argument has by membership in `C([0,T]; X_*)` and this carrier's bare pointwise identity did
      not. All of these restrictions weaken the hypothesis and hence
      strengthen this declaration; none narrows the label."
tags:
  - landau-damping
  - p20
  - p20a
  - reg-profile
  - existence-theory
  - continuation
---

# `LandauDamping/Limit/Existence/Extend.lean`

P20a **Part C, Layer J1**: the stitching apparatus, and one step of the continuation induction.

## What this module is for

P20's Layer H (`Limit/Existence/Glue.lean`) assembles an exhausting family of local solutions into
a global one, but had to **hypothesize** the family, because nothing could restart the Picard
iteration away from time `0`. P20a Part A removed that obstruction — the whole Picard surface is
base-time general — and this module is the first half of what the removal buys: an operation that
takes a solution on `[-rho, rho]` and two local solutions hung on its ends and returns **one**
solution on `[-(rho + r), rho + r]`.

## Main definitions

- `stitch` — the stitched field, `stitch u wm wp rho t = if t < -rho then wm t else if t <= rho
  then u t else wp t`.

## Main theorems

- `envBound_sub_trans`, `envBound_sub_symm` — the two pieces of envelope algebra the junction
  insertion needs: a triangle inequality *through an intermediate field*, in the `c - c'` spelling
  `Limit.RegIterZero.hlip` produces, and the symmetry of a difference envelope.
- `window_zero` — `Set.Icc (0 - rho) (0 + rho) = Set.Icc (-rho) rho`. The one rewrite reconciling
  the class's own window spelling with the symmetric one every statement here quotes.
- `RegIterZero.mono_radius` — the class shrinks freely in the window radius at a fixed base time.
- `regProfileRhsZero_integral_split` — `int_0^{t1} + int_{t1}^t = int_0^t`, the step that turns a
  base-`t1` Duhamel identity into a base-`0` one.
- `stitch_eq_mid`, `stitch_eq_right`, `stitch_eq_left` — the three unfoldings. The right and left
  ones hold on the **closed** overlaps and therefore need the matching hypotheses `wp rho = u rho`,
  `wm (-rho) = u (-rho)`; that is what lets `duhamel_stitch` rewrite the integrand by
  `intervalIntegral.integral_congr` with no null-set argument.
- `stitch_mem_cases` — every time of the long interval lies in one of the three closed pieces.
- `regIterZero_stitch` — **the stitched field is still in the iterate class.** `henv` and `hfib`
  are per-time; `hlip` is the substantive field, and is proved by inserting the junction(s) lying
  between `t` and `t'` and using `|t - j| + |j - t'| = |t - t'|`, with the sign analysis done
  explicitly (`abs_of_nonpos` after a `le_total` cascade).
- `duhamel_stitch` — **the Duhamel identity from `0` survives the stitch**, in three cases
  (middle / right wing / left wing).
- `exists_duhamel_extend` — **one extension step**, consuming the a-priori barrier twice.

## Mathematical role

This is the apparatus `MATH-P20-basetime-picard` said was missing. It is not a
re-parameterization of anything landed: the two-junction Lipschitz transport and the three-case
Duhamel identity are new arguments, which is why P20a's blueprint put Part C behind its own
checkpoint rather than pricing it as an assembly.

## Two things that are load-bearing and easy to miss

1. **The three pieces must share one Lipschitz constant `L`.** `regIterZero_stitch` states them at
   a common `L` because the junction insertion adds `L|t - j|` to `L|j - t'|`; with three
   different constants nothing adds. They do share one, but only under GATE P20a-A branch (A-i):
   every piece produced at a common **absolute** horizon `T` carries
   `L = Limit.rhsEnvConst d heps q0 T C_W Sf0 S`, which does not move with the base time. Under
   branch (A-ii) the constant would follow the base point and this statement would not typecheck
   as written.
2. **The barrier is applied twice in `exists_duhamel_extend`, and the second use is the one that
   makes the induction close.** The first application, to `u`, says the junction data `u (+-rho)`
   lie inside the barrier `B`, which is what the step family requires of a datum. The second, to
   the *stitched* field, pulls its envelope from the ball radius `B + 1` back down to `B`, so that
   the next step starts from a datum of radius `B` again. Without it the radii would be
   `B, B+1, B+2, ...` and no fixed step family would serve. That second application is also the
   only place where the barrier's quantification over **all** Duhamel-from-`0` solutions with the
   datum — rather than over the constructed one — is consumed, which is precisely why that
   quantification is not circular.

## Downstream users

`LandauDamping/Limit/Existence/Continuation.lean` (items C6-C9).

## Compatibility notes

- `stitch` is total in `t`: outside the three pieces' intervals it returns whatever the pieces
  happen to be. Every statement here carries a membership hypothesis, so no statement depends on
  the junk values.
- `regProfileRhsZero_integral_split` deliberately carries **no** interval-membership hypotheses.
  The P20a blueprint's item C1 listed `t1 in Icc (-rho) rho` and `t in Icc (-rho) rho`; they are
  not used by `intervalIntegral.integral_add_adjacent_intervals`, and dropping them strengthens
  the helper without changing any consumer.
- `stitch_eq_right` and `stitch_eq_left` carry `0 <= rho`, which the blueprint's item C2 did not
  list. It is genuinely needed: at `rho < 0` the guards `t < -rho` and `t <= rho` order the wrong
  way and the unfoldings are false.
- The a-priori barrier is stated in the **envelope**, matching
  `Limit.exists_global_regProfileRhsZeroSolution`; the `X_*` form the source states would
  additionally need the sup embedding (`MATH-P20-envelope-not-xlow`).
- **GATE P20-A branch (A-i) restatement, disclosed** (2026-08-28). `exists_duhamel_extend`'s
  `hbarrier` gained the hypothesis `sigma <= T`; nothing else in this module changed, and the
  declaration list is unchanged. Both applications inside the proof are at
  `sigma in {rho, rho + r}`, and `rho + r <= T`, so the restriction costs nothing here — what it
  buys is that the hypothesis is now derivable from the horizon-graded barrier `B : R -> R` of
  `Limit/Existence/Continuation.lean` by one `Limit.EnvBound.mono` against `Monotone B`. The
  unrestricted form asked for one constant at every horizon, which `prop:P00-continuation` does not
  prove. Restricting a hypothesis strictly strengthens the theorem
  (`DEC-P20-barrier-horizon-uniform`).
- **GATE P20-C branch (C-i) applied, disclosed** (2026-08-28). `exists_duhamel_extend`'s
  `hbarrier` gained two further hypotheses on its quantified `w`: continuous velocity fibres on
  `[-sigma, sigma]`, and interval-integrability of `regProfileRhsZero ... (w s)` from `0` there.
  Again nothing else changed and the declaration list is unchanged. The landed form quantified over
  an arbitrary `w` with no regularity at all, under which the Duhamel identity does not even mean
  what it says — Lean's `int_0^t` is `0` on a non-integrable integrand, so a `w` integrable at some
  `(k, eta)` and not at others satisfies the identity with junk. **Both applications supply both
  conjuncts for free, and this was verified by doing it rather than assumed**: the first use has
  `hclass` in hand, the second has `Limit.regIterZero_stitch`'s output, and in each case
  `Limit.RegIterZero.hfib` is the first conjunct and the class membership feeds
  `Limit.intervalIntegrable_regProfileRhsZero` for the second — the same call this module already
  made inside `duhamel_stitch`. The proof grew by six `have`s and no new lemma; the only structural
  change is that `duhamel_stitch`'s result is now named once instead of being re-elaborated twice
  (`DEC-P20-barrier-regularity-hypotheses`).
- **GATE P20-C branch (C-i') applied, disclosed** (2026-08-29). `exists_duhamel_extend`'s
  `hbarrier` gained a third hypothesis on its quantified `w`:
  `exists S, forall t in [-sigma, sigma], EnvBound q0 S (w t)`, `S` existentially bound and absent
  from the conclusion — the Lean transcription of the source's standing `f_eps in C([0,T]; X_*)`.
  Nothing else changed and the declaration list is unchanged. It is what
  `Limit.barrier_regProfileRhsZero` needs and what C-i's two slots provably cannot give (both are
  pointwise in `(k, eta)`, so `Limit.envSup q0 (w .)` is lower semicontinuous but need not be
  locally finite). **Both applications supply it for free, verified by doing it**: `S := B + 1`
  from `Limit.RegIterZero.henv`, on `hclass` at the first use and on
  `Limit.regIterZero_stitch`'s output at the second. The proof grew by two `have`s and no new
  lemma (`DEC-P20-barrier-local-boundedness`).

## Deferred tasks

`MATH-P20-apriori-barrier` — the barrier is still a hypothesis *of this declaration*, but its
**order-`0`** form is now a theorem of the repository
(`Limit.barrier_regProfileRhsZero`, composed at
`Limit.exists_global_regProfileRhsZeroSolution_unconditional`); its *shape* is fixed by
GATE P20a-C branch (C-i) and, since 2026-08-28/29, by GATE P20-A branch (A-i) —
`DEC-P20-barrier-horizon-uniform` — and GATE P20-C branches (C-i)/(C-i') —
`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness`.
Also `DEC-P20-moment-construction` (`alpha != 0`),
`MATH-P20-envelope-not-xlow` (the bridge to the `X_*` statement the label makes).
`MATH-P20-basetime-picard`, `DEC-P20a-partC-checkpoint` and `DEC-P20-barrier-local-boundedness` are
**closed** by this module together with `LandauDamping/Limit/Existence/Continuation.lean` and
`LandauDamping/Limit/Existence/Barrier/Unconditional.lean`.
