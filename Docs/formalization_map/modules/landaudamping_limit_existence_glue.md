---
module_path: LandauDamping/Limit/Existence/Glue.lean
import_path: LandauDamping.Limit.Existence.Glue
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: exists_global_regProfileRhsZeroSolution
    status: partial
    divergence: "The **assembly step** of the label (P20a blueprint item C10 — the headline is now
      `Limit.exists_global_regProfileRhsZeroSolution_of_barrier` in
      `LandauDamping/Limit/Existence/Continuation.lean`, which calls this). The label's
      `T_eps^max = infinity` conclusion at the single moment index `α = 0`,
      in the pointwise envelope rather than in `X_*`, and with **both** of the label's inputs taken
      as hypotheses rather than proved: the a-priori bound is assumed (`MATH-P20-apriori-barrier`,
      which is what GATE P20-A branch (A-i) directed), and so is the exhausting family of local
      solutions the continuation argument would produce — the latter is no longer a debt of the
      repository, since P20a Part C constructs it in
      `Limit.exists_family_regProfileRhsZeroSolution`, but it remains a hypothesis *of this
      declaration*. What is proved is that those inputs suffice. The barrier constant is
      **horizon-graded**, `B : ℝ → ℝ` monotone, with the conclusion read at the covering horizon
      (`EnvBound q0 (B (glueIndex t)) (C t)`); this is what the label proves and the landed
      single-real form was strictly stronger than it (`DEC-P20-barrier-horizon-uniform`).
      **The landed version of this theorem was also vacuous**: its hypothesis bundle (one
      `Limit.PicardSetup` at every natural horizon) is satisfiable only at the zero datum over the
      zero equilibrium once `1 <= d`, which `Limit.picardSetup_all_horizons_degenerate` now proves;
      P20a Part B restated it against the base-point-uniform step family of
      `Limit.exists_picardSetup`, which `Limit.exists_stepFamily_all_radii` shows is inhabited at
      every admissible datum and every datum radius (`MATH-P20a-global-headline-vacuous`)."
  - label: prop:P00-continuation
    declaration: glue_coherent_of_unique_graded
    status: partial
    divergence: "Coherence of the label's exhausting family, at `α = 0` and in the envelope,
      derived from `Limit.duhamel_unique_long` rather than assumed, with member `n` obeying the
      barrier at its own horizon (`EnvBound q0 (B n)`, `B` monotone). The comparison of members
      `i <= j` is run at the larger constant `B j`, so the step family must be available at every
      datum radius. The family itself and the barrier remain hypotheses."
  - label: prop:P00-continuation
    declaration: glue_coherent_of_unique
    status: partial
    divergence: "The horizon-uniform specialization of `glue_coherent_of_unique_graded`, at a
      constant barrier. Weaker than the row above in that a single real `B` serving every horizon
      is strictly stronger than what the label proves — the label's constant grows with the
      horizon — so this shape is retained only for the graded (`Hi`) and Gevrey consumers that
      still call it, and is not used by the order-`0` chain
      (`DEC-P20-barrier-horizon-uniform`, `MATH-P20-apriori-barrier`)."
  - label: prop:P00-continuation
    declaration: glue_solves
    status: partial
    divergence: "The assembly step of the label's continuation argument, at `α = 0` only: a
      coherent family of local solutions on `[-n, n]` yields one field on all of `ℝ` satisfying
      `eq:reg-profile` at every time. The family is hypothesized rather than continued
      (`MATH-P20-basetime-picard`). The envelope constant is allowed to grow with the horizon
      (`Sn : ℕ → ℝ`), which is **not** a weakening relative to the label: the label's own constant
      grows with the horizon too, and it is the horizon-uniform reading that was too strong
      (`DEC-P20-barrier-horizon-uniform`)."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - gate-p20a
  - global-existence
---

# `LandauDamping/Limit/Existence/Glue.lean`

P20 **Layer H**, GATE **P20-A** branch **(A-i)**: the global-in-time statement for
`eq:reg-profile` at `α = 0`, on all of `ℝ`, conditional on a barrier.

## What is proved, and what is assumed

The theorem is an implication, and being precise about which side of it each ingredient sits on is
the whole point of this page.

**Proved.** A coherent family of solutions on the intervals `[−n, n]`, `n : ℕ`, assembles into a
**single** field on all of `ℝ` that takes the datum at `t = 0`, carries the barrier at every time
— at the covering horizon's value `B (glueIndex t)`, the barrier being horizon-graded — has
continuous velocity fibres, and satisfies `eq:reg-profile` at `α = 0` at **every** `t : ℝ` as a
genuine two-sided `HasDerivAt`. Coherence is *not* assumed: `glue_coherent_of_unique_graded`
derives it from `Limit.duhamel_unique_long`.

**Assumed.** The family itself, and the barrier.

* The barrier is assumed *by design*: GATE P20-A resolved to branch (A-i), which directed that no
  `ε`-dependent a-priori bound be built (`MATH-P20-apriori-barrier`).
* The family is assumed because producing it requires the stitching apparatus of P20a Part C,
  which is behind the `DEC-P20a-partC-checkpoint` gate. The Picard machinery it will run on is now
  base-time general (`Limit.duhamelMapZero ε W f0 t0 c_in`, `Limit.PicardSetup d ε q0 t0 r T …`),
  which is the part of `MATH-P20-basetime-picard` that P20a Part A discharged; the entry stays open
  until Part C lands.

## Two things that were measured, not assumed

Both were checked before the hypothesis was accepted, because either one would have made the
conditionality avoidable:

1. **No change of variables reduces base time `t₀` to base time `0`.** `eq:reg-profile` is
   non-autonomous through the shear `η − t·l`, and `l` ranges over the summation, so no single
   translation of `η` absorbs a translation of `t`; `f⁰` carries no time dependence to absorb it
   either. Splitting the integral, `∫_{t₀}^t = ∫_0^t − ∫_0^{t₀}`, turns the base-time Duhamel map
   into the base-`0` map at a *datum that depends on the unknown*, so it is not an instance either.
2. **A large ball is not a substitute for continuation.** `PicardSetup.hball` reads
   `Sin + C(T)(S)·r ≤ S`, and for the quadratic nonlinearity `C(S)` grows like `S²`, so **no**
   choice of `S` satisfies it at large elapsed time. This is exactly why global existence needs
   continuation and an a-priori bound rather than a bigger ball.
3. **The landed hypothesis bundle was empty, and that is now a theorem.**
   `picardSetup_all_horizons_degenerate` shows that one `Limit.PicardSetup` at *every* natural
   horizon, with shared envelope data, forces `S_{f⁰} = S = S_in = 0` and hence `c_in = 0`,
   `f⁰_0 = 0` — the two degeneracies the local headline's nondegeneracy conclusion denies. The
   Archimedean step needs only `1 ≤ shearEnvConst` (`one_le_shearEnvConst`). Registered as
   `MATH-P20a-global-headline-vacuous`; P20a Part B is the repair.

## Main definitions

- `glueIndex` — `glueIndex t = ⌈|t|⌉₊`, the least horizon covering `t`.
- `glue` — the glued field, `glue c t = c (glueIndex t) t`.

## Main theorems

- `one_le_shearEnvConst` — **the shear's envelope constant is at least `1`** in every dimension
  `d >= 1`, at every horizon: `(sqrt 2)^{q0} >= 1`, the zero mode always lies in `Pi_eps`'s support
  so `regModeWeight >= 1`, and `d >= 1`. No cancellation can hide behind the shear constant, which
  is what makes the vacuity below a theorem rather than an estimate.
- `picardSetup_all_horizons_degenerate` — **the landed global headline's hypothesis bundle is
  satisfiable only at the zero datum over the zero equilibrium.** `MATH-P20a-global-headline-vacuous`
  as a theorem.
- `exists_stepFamily_all_radii` — the dual check for the horizon-graded bundle: a step family
  uniform in the base time **and** in the datum radius, being `Limit.exists_picardSetup` read at
  each radius `S` and each absolute horizon `T`. Needed because under a graded barrier the datum
  radius `B n` moves with the horizon and the coherence comparison is unbounded in `n`.
- `exists_stepFamily` — the fixed-radius specialization of the previous item, retained because the
  graded (`Hi`) and Gevrey layers still call it at one radius.
- `abs_le_glueIndex`, `glue_apply`, `glue_eq_of_le` — the index arithmetic, and that the glue agrees
  with *every* admissible member, not just the one it is defined by.
- `glue_solves` — the assembly. The derivative is obtained by
  `HasDerivAt.congr_of_eventuallyEq` at horizon `⌈|t|⌉₊ + 1`: taking one **more** than the ceiling
  is what makes `|t| < n` strict, so that the member's *open* interval of validity contains a whole
  neighbourhood of `t` and the local agreement is an `EventuallyEq`.
- `envBound_glue_of_barrier` — the constant-constant case. ⚠ **Not** what `prop:P00-continuation`
  asserts (the label's constant grows with the horizon); retained unchanged only for the Gevrey
  consumer, and no longer used by the order-`0` chain.
- `glue_coherent_of_unique_graded` — coherence from uniqueness at a **horizon-graded** barrier,
  comparing two members at the smaller horizon and the larger constant, through
  `Limit.duhamel_unique_long` at absolute horizon `m + 1`.
- `glue_coherent_of_unique` — its horizon-uniform specialization, `B := fun _ => B`.
- `exists_global_regProfileRhsZeroSolution` — the headline, concluding
  `EnvBound q0 (B (glueIndex t)) (C t)` at every `t`.

## Mathematical role

This is the packet's reason for existing, in the form the packet can currently support: before P20
nothing in the repository constructed a non-trivial solution of `eq:reg-profile` at all, and the
`α = 0` global statement is now available from a barrier plus a continuation step.

⚠ **It is not yet `Limit.RegProfileSolution`.** Inhabiting that structure needs `hvel` and `heqn`
on the whole truncated `α`-range, which `DEC-P20-moment-construction` records as undelivered; so
blueprint items 49 and 50 in their scoped form (`Limit.exists_regProfileSolution_of_barrier`,
`_nondegenerate`) are **not** provided, and what is here is their `α = 0` shadow.

## Compatibility notes

- The family is indexed by `n : ℕ` with horizon exactly `n`, rather than by an abstract exhausting
  sequence of horizons. Any exhausting family reindexes to this one, and it lets `glueIndex` be
  `Nat.ceil` rather than a choice function.
- `Sn : ℕ → ℝ` in `glue_solves` deliberately allows the envelope constant to grow with the horizon.
  That is no longer merely "what no a-priori bound looks like": it is what the **source's own**
  bound looks like, and `exists_global_regProfileRhsZeroSolution` now instantiates it at
  `Sn := fun n => B n` rather than defeating it with `Sn := fun _ => B`.
- **GATE P20-A branch (A-i) restatement, disclosed** (2026-08-28). The barrier constant of
  `exists_global_regProfileRhsZeroSolution` moved from a real `B` bound before the horizon to a
  monotone `B : ℝ → ℝ` read at the horizon, and its conclusion from `∀ t, EnvBound q0 B (C t)` to
  `∀ t, EnvBound q0 (B (glueIndex t)) (C t)`. `glue_solves` needed **no** change (it was already
  graded), and `envBound_glue_of_barrier` became redundant here — `glue_solves`' own second
  conjunct, which this proof used to discard with a `_`, now supplies the conclusion directly.
  ⚠ **Three declarations were deliberately not repaired in that pass**: `exists_stepFamily`,
  `glue_coherent_of_unique` and `envBound_glue_of_barrier` keep their landed statements because
  `Limit/Existence/ContinuationHi.lean` and `Limit/Existence/Gevrey/FieldsGlobal.lean` — outside
  that invocation's scope — still consume them at one constant. The first two are now
  specializations of the graded forms, so nothing is proved twice. Carried by
  `DEC-P20-barrier-horizon-uniform`.
- **GATE P20-C branch (C-i) does not reach this module, and the reason is a naming coincidence.**
  That gate (applied 2026-08-28 to `Limit/Existence/{Extend,Continuation}.lean`) adds fibre
  continuity and interval-integrability of the quantified `w` to the *a-priori barrier* — the
  hypothesis quantified over **all** Duhamel-from-`0` solutions. The hypothesis named `hbarrier` in
  this module is a different proposition with the same nickname: the *already-constructed* family's
  per-member envelope bound `∀ n, ∀ t ∈ [−n, n], EnvBound q0 (B n) (c n t)`, which quantifies over
  nothing and needs no regularity. Continuity and integrability of the family members are carried
  here as their own separate hypotheses (`hcont`, `hint`) and always were. No declaration on this
  page changed in that pass (`DEC-P20-barrier-regularity-hypotheses`).
- **P20a Part B restatement, disclosed** (GATE P20a-B branch (B-i)). `glue_coherent_of_unique` and
  `exists_global_regProfileRhsZeroSolution` had their hypothesis `P : ∀ n : ℕ, PicardSetup … (n:ℝ)
  …` replaced by the horizon-graded step family, and `glue_coherent_of_unique` lost its graded
  envelope `Sn`. `glue_solves` and `envBound_glue_of_barrier` were **untouched** by that pass.
- ⚠ **Deviation from the P20a blueprint's item B3, disclosed.** The blueprint wrote the replacement
  hypothesis with the step length bound OUTSIDE the horizon quantifier
  (`∃ r > 0, ∀ T, ∀ t0, …`). That shape is unsatisfiable for the same Archimedean reason as the
  landed one — `L(T) → ∞`, so `L(T)·r ≤ 1/2` fails at large `T` for any fixed `r > 0` — i.e. it
  would have reproduced the defect being repaired. The landed form is the horizon-graded
  `∀ T, ∃ r > 0, r ≤ 1, ∀ t0, …`, a **weaker** hypothesis (so a stronger theorem), and exactly
  what `Limit.exists_picardSetup` produces.

## Downstream users

`LandauDamping/Limit/Existence/Extend.lean` and `LandauDamping/Limit/Existence/Continuation.lean`
(P20a Part C). ⚠ **Role change, P20a blueprint item C10.**
`exists_global_regProfileRhsZeroSolution` is no longer the packet's headline: it is the **assembly
step** that `Limit.exists_global_regProfileRhsZeroSolution_of_barrier` calls, having been handed a
constructed exhausting family rather than a hypothesized one. Its statement did not change in that
pass; it changed in the later GATE P20-A(A-i) pass, which regraded its barrier constant by the
horizon (see the compatibility note above).

`LandauDamping/Limit/Existence/ContinuationHi.lean` and
`LandauDamping/Limit/Existence/Gevrey/FieldsGlobal{,Hi}.lean`,
`Gevrey/ClosureGlobalHi.lean` consume the **retained horizon-uniform** declarations
(`exists_stepFamily`, `glue_coherent_of_unique`, `envBound_glue_of_barrier`). Repairing those
layers to the graded barrier is a separate invocation.

## Deferred tasks

`DEC-P20-barrier-horizon-uniform` (the graded/Gevrey layers still carry the horizon-uniform
barrier, and the three retained specializations above go with them),
`MATH-P20-apriori-barrier` (the barrier itself),
`DEC-P20-moment-construction` (`α ≠ 0`, hence `Limit.RegProfileSolution`),
`MATH-P20-envelope-not-xlow` (the bridge to the `X_*` statement the label makes).
`MATH-P20a-global-headline-vacuous` is **closed** by `picardSetup_all_horizons_degenerate` together
with the restated `glue_coherent_of_unique` / `exists_global_regProfileRhsZeroSolution`.
`MATH-P20-basetime-picard` is **closed** by P20a Part C: Part A discharged the base-time
generalization and `Limit.exists_family_regProfileRhsZeroSolution` now constructs the exhausting
family this module takes as a hypothesis, so the entry's trigger ("the family hypothesis is
discharged from the barrier alone") has fired. `DEC-P20a-partC-checkpoint` is **closed** with it —
Part C was approved as structured and landed.
