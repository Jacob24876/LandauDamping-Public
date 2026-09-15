---
module_path: LandauDamping/Limit/Existence/Continuation.lean
import_path: LandauDamping.Limit.Existence.Continuation
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: exists_global_regProfileRhsZeroSolution_of_barrier
    status: partial
    divergence: "The label's `T_eps^max = infinity` conclusion, at the multi-index `alpha = 0` only
      (`DEC-P20-moment-construction`) and in the pointwise weighted envelope on the coefficient
      carrier rather than in `X_*`, with the label's a-priori bound taken as a hypothesis rather
      than proved *in this declaration* (`MATH-P20-apriori-barrier`; the hypothesis is discharged
      one module downstream, by `Limit.barrier_regProfileRhsZero` fed in at
      `Limit.exists_global_regProfileRhsZeroSolution_unconditional`, so the order-`0` bound is a
      theorem of the repository even though it is a hypothesis of this statement). The exhausting
      family of local solutions is **no
      longer** hypothesized: it is constructed here from the barrier alone, so exactly one
      hypothesis remains where the landed
      `Limit.exists_global_regProfileRhsZeroSolution` carried two. This declaration is the
      headline; that one is now the assembly step it calls. The barrier constant is
      **horizon-graded** (`B : R -> R` monotone, read at `B sigma`), which is what the label
      proves — its constant grows with the horizon — and the conclusion is correspondingly graded,
      `EnvBound q0 (B (glueIndex t)) (C t)` rather than one constant for all time
      (`DEC-P20-barrier-horizon-uniform`). The hypothesised barrier is asked for only at fields `w`
      with continuous velocity fibres, an interval-integrable right-hand side and some a-priori
      envelope bound on the window, all three of which the label's
      own `X_*`-valued argument has by membership in `C([0,T]; X_*)`; that qualification *weakens*
      the hypothesis and so strengthens this declaration, and it is not a narrowing of the label
      (`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness`)."
  - label: prop:P00-continuation
    declaration: exists_family_regProfileRhsZeroSolution
    status: partial
    divergence: "The continuation half of the label, at `alpha = 0` and in the envelope: an
      exhausting family of Duhamel-from-`0` solutions on `[-n, n]`, `n : N`, member `n` obeying the
      horizon-graded barrier at its own horizon (`EnvBound q0 (B n)`). Same two disclosed
      narrowings as the headline row (`alpha = 0` only; the barrier hypothesized, now qualified by
      fibre continuity, interval-integrability and an a-priori envelope bound of its quantified
      `w`, all of which weaken it), and the
      family is indexed by `n : N` with horizon exactly `n` rather than by an abstract exhausting
      sequence of horizons."
  - label: prop:P00-continuation
    declaration: exists_duhamel_radius
    status: partial
    divergence: "The label's continuation iterated a FINITE number `j : N` of times, reaching
      radius `j.r` below a fixed absolute horizon `T`, at `alpha = 0` and in the envelope, with the
      barrier hypothesized. The label asserts the conclusion `T_eps^max = infinity` directly; this
      is the induction that produces it. The barrier is asked for only at horizons `sigma <= T`,
      so its single real `B` is the graded barrier's value at this induction's absolute horizon
      (`DEC-P20-barrier-horizon-uniform`), and only at `w` with continuous velocity fibres, an
      interval-integrable right-hand side (`DEC-P20-barrier-regularity-hypotheses`) and an a-priori
      envelope bound on the window (`DEC-P20-barrier-local-boundedness`); all of these
      restrictions weaken the hypothesis and hence strengthen the declaration."
  - label: prop:P00-continuation
    declaration: exists_duhamel_on_Icc
    status: partial
    divergence: "Same scope as the row above, with the step count chosen as `ceil (rho/r)` so that
      an arbitrary radius `rho` with `rho + r <= T` is reached rather than only the multiples of
      the step length."
tags:
  - landau-damping
  - p20
  - p20a
  - reg-profile
  - existence-theory
  - continuation
  - global-existence
  - headline
---

# `LandauDamping/Limit/Existence/Continuation.lean`

P20a **Part C, Layer J2**: the exhausting family, constructed, and the global headline that
follows from the barrier alone.

## What changed here

`Limit.exists_global_regProfileRhsZeroSolution` (Layer H, as repaired by P20a Part B) carried
**two** hypotheses: an a-priori barrier and an exhausting family of local solutions. This module
discharges the second. `exists_global_regProfileRhsZeroSolution_of_barrier` carries **one**.

That is exactly the trigger of register entry `MATH-P20-basetime-picard`, and the reason Part C
existed.

## Main theorems

- `hasDerivAt_of_duhamel` — a Duhamel-from-`0` solution in the iterate class satisfies
  `eq:reg-profile` at `alpha = 0` at every interior time, as a two-sided `HasDerivAt`. The landed
  `Limit.picardLimitZero_hasDerivAt` proves this for the Picard limit itself; the field the
  continuation produces is a *stitch* of Picard limits, so the same FTC argument is needed one
  level up, decoupled from `Limit.PicardSetup`.
- `exists_duhamel_radius` — **the induction**: every radius `j.r`, `j : N`, below the absolute
  horizon is reached, by iterating `Limit.exists_duhamel_extend`.
- `exists_duhamel_on_Icc` — every radius `rho` with `rho + r <= T` is reached, taking
  `j := ceil (rho/r)` steps and restricting.
- `exists_family_regProfileRhsZeroSolution` — **the exhausting family**, on `[-n, n]` for every
  `n : N`, with the datum at `0`, the barrier at the member's own horizon (`EnvBound q0 (B n)`),
  continuous velocity fibres, integrable integrand, the Duhamel identity, and the equation on the
  open interval. This is exactly the hypothesis list of
  `Limit.exists_global_regProfileRhsZeroSolution`.
- `exists_global_regProfileRhsZeroSolution_of_barrier` — **the headline**, concluding
  `EnvBound q0 (B (glueIndex t)) (C t)` at every `t : R` from the horizon-graded barrier alone.
- `regProfileRhsZero_zero_potential` — at `W = 0` the vector field vanishes identically, both
  halves being built from `FieldTrace.fieldCoeff` and its `W-hat(l)` factor.
- `barrier_of_zero_potential` — consequently the a-priori barrier holds **outright** at zero
  potential, at every datum, every equilibrium and every monotone grading `B`: the Duhamel identity
  reads `w t = c_in`, so `B 0` is the bound and monotonicity raises it to `B sigma`. It proves the
  regularity-qualified shape without using either new conjunct, which is the one site where the
  gate's "free at every call site" claim had to hold for a *producer* of a barrier rather than a
  consumer.
- `exists_global_regProfileRhsZeroSolution_of_barrier_nonvacuous` — the headline's hypothesis
  bundle **no longer forces** the datum or the equilibrium to be zero. See the vacuity section
  below for exactly what this does and does not establish — it is an implication, not a witness.

## Vacuity check, done rather than asserted

`run_acceleration.md` section 7, and the specific lesson of `MATH-P20a-global-headline-vacuous`:
for an implication, "each hypothesis is individually satisfiable" is **not** the check — the check
is whether the *conjunction* is. The landed global headline failed exactly this, and the failure
was invisible for a full packet because the conjunction was never instantiated.

`exists_global_regProfileRhsZeroSolution_of_barrier_nonvacuous` removes the forcing. The witness is
`W = 0`, chosen because it leaves the datum and the equilibrium completely free — which is
precisely where the landed bundle collapsed (`Limit.picardSetup_all_horizons_degenerate` forces
`c_in = 0` and `f0 0 = 0`).

⚠ **What it does not show.** This is an implication over `c_in`/`f0`, not a witness: no declaration
here exhibits a concrete nonzero pair discharging `EnvBound q0 (B 0) c_in` and
`EnvBound (q0+1) Sf0 (f0 0)` (easy to construct, e.g. from a Schwartz bump, but unformalized).
There is also no instance at a *nonzero* potential; at `W = 0` the equation degenerates to
`d_t a = 0`. Producing a nondegenerate-potential instance means proving the barrier, i.e.
`MATH-P20-apriori-barrier`. So the honest statement is: the bundle's constraint on the datum and
equilibrium is gone, and the only things standing between that and a genuinely nondegenerate
global solution are a concrete nonzero datum/equilibrium pair (routine) and the barrier itself
(`MATH-P20-apriori-barrier`, the real open item).

## Why the induction closes, and what would break it

Two things, both decided upstream rather than here:

1. **The step length does not shrink.** `Limit.exists_picardSetup` returns, at each *absolute*
   horizon `T`, one `r > 0` valid at **every** base time with `|t0| + r <= T` and at every datum
   inside the barrier — because the ball and contraction constants are evaluated at `T`, not at
   the base point. That is GATE P20a-A branch (A-i). Under branch (A-ii) the constants are
   evaluated at `|t0| + r`, so the admissible step would shrink as the base point moves outward
   and the induction would stall at a finite radius: the classical maximal-interval failure,
   reproduced as a formalization artefact.
2. **The ball radius does not grow.** Each step lands in the ball of radius `B + 1` and the
   barrier pulls it back to `B` before the next step starts. Without that second barrier
   application (inside `Limit.exists_duhamel_extend`) the radii would climb and no fixed step
   family would serve.

At horizon `n : N` the local theory is run at absolute horizon `T := n + 1`, which leaves room for
the last step: the solution is needed only out to radius `n`, and `n + r <= n + 1` because
`Limit.exists_picardSetup` returns `r <= 1`.

## Mathematical role

Before this module, the repository's global statement for `eq:reg-profile` was an implication
whose antecedent nobody could supply. It is now an implication with one hypothesis — the a-priori
bound of `prop:P00-continuation` — which is a genuinely separate mathematical task
(`MATH-P20-apriori-barrier`) and not a formalization gap.

⚠ **It is still not `Limit.RegProfileSolution`.** Inhabiting that structure needs `hvel` and
`heqn` over the whole `alpha`-range; what is here is their `alpha = 0` shadow
(`DEC-P20-moment-construction`).

## Downstream users

- `Limit/Existence/Barrier/Regularity.lean` (and, through it, the whole `Barrier/` chain) imports
  this module for `Limit.hasDerivAt_of_duhamel` and the class apparatus.
- `Limit/Existence/Barrier/Unconditional.lean` —
  `Limit.exists_global_regProfileRhsZeroSolution_unconditional` instantiates
  `exists_global_regProfileRhsZeroSolution_of_barrier` at the proved barrier
  `Limit.barrier_regProfileRhsZero`, discharging `hbarrier` outright.

`LandauDamping/All.lean` imports this module.

## Compatibility notes

- **P20a blueprint item C10, disclosed.** `Limit.exists_global_regProfileRhsZeroSolution` is
  **kept**, with its role changed from "the headline" to "the assembly step": it is what
  `exists_global_regProfileRhsZeroSolution_of_barrier` calls, and its own `alignment:` row on
  `landaudamping_limit_existence_glue.md` stays, now describing an assembly rather than the
  packet's conclusion.
- The barrier hypothesis is GATE **P20a**-C branch (C-i)'s quantification — over **all**
  Duhamel-from-`0` solutions with the given datum, which is what keeps it non-circular; a different
  gate from GATE **P20**-C branch (C-i), which qualifies *which* `w` that quantifier ranges over
  and is the last bullet of this list — with GATE
  P20-A branch (A-i)'s constant: a **monotone `B : R -> R` read at the horizon**, not a single
  real. **This reverses the earlier note on this page**, which said the horizon-graded variant
  "was explicitly not taken, so nothing here allows `B` to depend on the horizon". It was taken,
  2026-08-28, because `prop:P00-continuation`'s constant grows with the horizon and the
  single-constant reading was therefore strictly stronger than the source — dischargeable nowhere
  in the tree except at `W = 0`. See `DEC-P20-barrier-horizon-uniform` and
  `MATH-P20-apriori-barrier`.
- **GATE P20-A branch (A-i) restatement, disclosed** (2026-08-28), declaration by declaration.
  `exists_duhamel_radius` and `exists_duhamel_on_Icc` keep a single real `B` and gain `sigma <= T`
  on their `hbarrier` (a weakening, hence a strengthening of the theorems);
  `exists_family_regProfileRhsZeroSolution`,
  `exists_global_regProfileRhsZeroSolution_of_barrier`, `barrier_of_zero_potential` and
  `exists_global_regProfileRhsZeroSolution_of_barrier_nonvacuous` take `B : R -> R` with
  `hBmono : Monotone B`, a datum inside `B 0`, and a conclusion at `B (glueIndex t)`. No
  declaration needed new mathematics: the whole ripple is signature edits plus
  `Limit.EnvBound.mono` insertions. Inside `exists_family_regProfileRhsZeroSolution` the member at
  horizon `n` is built by the extension induction at the single constant `B (n + 1)` (its absolute
  horizon) and its envelope is then sharpened back to `B n` by one further application of the
  graded barrier to the solution just built.
- **GATE P20-C branch (C-i) applied, disclosed** (2026-08-28). Every `hbarrier` on this page now
  asks its quantified `w` for two further things: continuous velocity fibres on the window, and
  interval-integrability of `regProfileRhsZero ... (w s)` from `0` on the window. The landed form
  quantified over an arbitrary `w` with **no** measurability, continuity, integrability or a-priori
  finiteness — under which Lean's `int_0^t` returns `0` on a non-integrable integrand, so a `w`
  integrable at some `(k, eta)` and not at others satisfied the Duhamel identity with junk and was
  nonetheless asked to obey the envelope bound. Two added conjuncts on a hypothesis is a strict
  **weakening** of that hypothesis, so every declaration here is strictly **stronger** than its
  landed version and no conclusion moved. The blueprint's "both call sites can supply what is
  missing, at no cost" was verified by doing it, not assumed: at all three applications
  (two inside `Limit.exists_duhamel_extend`, one here in
  `exists_family_regProfileRhsZeroSolution`) a `Limit.RegIterZero` class is already in hand, whose
  `hfib` field is the first conjunct and whose membership feeds
  `Limit.intervalIntegrable_regProfileRhsZero` for the second; the two facts supplied inside
  `exists_family_regProfileRhsZeroSolution` are literally the family's own third and fourth
  conclusion clauses. `barrier_of_zero_potential` proves the new shape ignoring both.
  See `DEC-P20-barrier-regularity-hypotheses`.
- **GATE P20-C branch (C-i') applied, disclosed** (2026-08-29) — **the refinement that makes
  `hbarrier` provable, and the reason this module is no longer conditional in practice.** Every
  `hbarrier` on this page gains one further conjunct on its quantified `w`:
  `exists S, forall t in [-sigma, sigma], EnvBound q0 S (w t)`, with `S` existentially bound and
  **absent from the conclusion**. That is the Lean transcription of the source's standing
  `f_eps in C([0,T]; X_*)`: `prop:P00-continuation` is a continuation criterion for a solution
  already in the Banach space, not an existence statement for an arbitrary function satisfying the
  integral identity. It is **not** derivable from C-i's two slots, and the reason is structural —
  both are pointwise in `(k, eta)`, so `Limit.envSup q0 (w .)` is lower semicontinuous but need not
  be locally finite, and the openness half of a continuous induction has no input. As with C-i, a
  further conjunct strictly weakens the hypothesis and strictly strengthens every declaration here;
  nothing in any conclusion moved. The "free at all three call sites" claim was verified by doing
  it and **held**: `S := B + 1` from `Limit.RegIterZero.henv` at both applications inside
  `Limit.exists_duhamel_extend`, and `S := B (n + 1)` inside
  `exists_family_regProfileRhsZeroSolution`, where it is literally the envelope bound
  `exists_duhamel_on_Icc` already returns and which the sharpening step then improves to `B n`.
  `barrier_of_zero_potential` proves the stronger shape without using it. With this,
  `Limit.barrier_regProfileRhsZero` fills the slot and
  `Limit.exists_global_regProfileRhsZeroSolution_unconditional`
  (`Limit/Existence/Barrier/Unconditional.lean`) is the barrier-free theorem. See
  `DEC-P20-barrier-local-boundedness`, closed by that landing.
- The barrier is stated in the **envelope**, not in `xlowNorm`; a consumer arriving from the
  `X_low`/Gevrey side would additionally need the sup embedding
  (`MATH-P20-envelope-not-xlow`).
- `hasDerivAt_of_duhamel` was written rather than carrying `heqn` as a fifth conclusion through
  items C5/C6, which the blueprint left as a choice at the checkpoint. It is ~45 lines and is
  reusable at any base-`0` Duhamel solution, whereas carrying the clause would have widened three
  statements.

## Deferred tasks

`MATH-P20-apriori-barrier` — its **order-`0`** form is now **discharged**, by
`Limit.barrier_regProfileRhsZero` (`Barrier/Main.lean`) fed into this module's headline at
`Limit.exists_global_regProfileRhsZeroSolution_unconditional` (`Barrier/Unconditional.lean`); the
entry stays open only for the graded (`Hi`) and Gevrey chains.
`DEC-P20-barrier-horizon-uniform` (the graded (`Hi`) and Gevrey layers still carry the
horizon-uniform `hbarrierHi`; regrading them is a separate invocation, which is also where GATE
P20-C branches (C-i)/(C-i') must be applied to `hbarrierHi` — they have landed here for the
order-`0` chain only, `DEC-P20-barrier-regularity-hypotheses`),
`DEC-P20-moment-construction` (`alpha != 0`, hence `Limit.RegProfileSolution`),
`MATH-P20-envelope-not-xlow` (the bridge to the `X_*` statement the label makes).
`MATH-P20-basetime-picard`, `DEC-P20a-partC-checkpoint` and `DEC-P20-barrier-local-boundedness`
are **closed** by this module and its downstream composition.
