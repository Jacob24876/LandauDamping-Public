---
module_path: LandauDamping/Limit/Existence/Barrier/Unconditional.lean
import_path: LandauDamping.Limit.Existence.Barrier.Unconditional
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-continuation
    declaration: exists_global_regProfileRhsZeroSolution_unconditional
    status: partial
    divergence: "The label's `T_eps^max = infinity` conclusion together with its a-priori bound,
      with **no** hypothesis left over: the bound is supplied by `Limit.barrier_regProfileRhsZero`
      rather than assumed, which is what distinguishes this declaration from
      `Limit.exists_global_regProfileRhsZeroSolution_of_barrier`. It is narrower than the label in
      four disclosed ways. (1) The multi-index `alpha = 0` only
      (`DEC-P20-moment-construction`), and in the pointwise weighted envelope on the coefficient
      carrier rather than in `X_*` (`MATH-P20-envelope-not-xlow`). (2) It needs `(d : R) < q0`,
      which the label does not state (`MATH-P20-barrier-q0-threshold`). (3) It carries
      conjugate-symmetry hypotheses on `W-hat`, on the equilibrium and on the datum, which
      `ass:P00-potential` as landed does not supply (`MATH-P08-Wreal`) — the solution's own
      conjugate symmetry is proved rather than assumed. (4) The bound is two-sided in time where
      the label states `[0, T]`, and its constant is horizon-graded, read at
      `(Limit.glueIndex t : R) = ceil |t|`, which is faithful to the label's own `T`-dependent
      constant (`DEC-P20-barrier-horizon-uniform`)."
tags:
  - landau-damping
  - p20
  - barrier
  - continuation
  - global-existence
  - reg-profile
  - existence-theory
  - headline
---

# `LandauDamping/Limit/Existence/Barrier/Unconditional.lean`

The closing module of the P20 order-`0` barrier packet: **global existence for `eq:reg-profile` at
`alpha = 0` with no barrier hypothesis**.

## What this module is for

`Limit/Existence/Continuation.lean`'s headline
`Limit.exists_global_regProfileRhsZeroSolution_of_barrier` produces a global solution *given* a
horizon-graded a-priori barrier. `Limit/Existence/Barrier/Main.lean`'s
`Limit.barrier_regProfileRhsZero` *proves* that barrier, at `Limit.barrierConst` built from the
parameters and the datum alone. This module composes them.

The composition is the point: it is what makes "`MATH-P20-apriori-barrier`'s order-`0` form is
discharged" a statement the type checker verifies rather than one a docstring asserts.
`Limit.exists_global_regProfileRhsZeroSolution_unconditional` is the only declaration in the tree
that concludes a global solution obeying `eq:P00-continuation`'s bound while mentioning neither
`hbarrier` nor `hbarrierHi`.

## Main definitions

- `barrierGrade` — `Limit.barrierConst` clamped below `0`: `barrierGrade ... sigma = barrierConst
  ... (max sigma 0) ...`. See the compatibility note on why the clamp is needed and why it is free.

## Main theorems

- `shearEnvConst_mono_of_nonneg` — the shear constant grows with the horizon on `[0, infinity)`,
  which is `Limit.shearEnvConst_le_of_abs_le` read at `|sigma| = sigma`. Root of the monotonicity
  induction below.
- `l2GrowthRate_mono_of_nonneg`, `barrierL2Bound_mono_of_nonneg` — the `L^2` growth rate of
  `eq:P00-L2-growth` and the horizon's `L^2` budget `N-bar(sigma) = N_in exp(kappa(sigma) sigma)`
  grow with the horizon on `[0, infinity)`.
- `barrierForcing_mono_of_nonneg`, `barrierRate_mono_of_nonneg` — the forcing `a` and rate `b` of
  `eq:P00-Y-ode` grow with the horizon on `[0, infinity)`. Each is a product of nonnegative
  monotone factors; `b`'s streaming factor `(1 + sigma)` is the one that turns around below `-1`,
  which is why every statement here is restricted to `[0, infinity)`.
- `barrierConst_mono_of_nonneg` — **the barrier constant grows with the horizon** on
  `[0, infinity)`: `B(sigma) = (S_in + a(sigma) sigma) exp(b(sigma) sigma)`.
- `barrierConst_zero` — at the degenerate horizon the constant is `S_in` exactly.
- `barrierGrade_of_nonneg`, `barrierGrade_zero`, `barrierGrade_monotone` — the clamped grading
  agrees with `barrierConst` on `[0, infinity)`, equals `S_in` at `0`, and is `Monotone` on all of
  `R`, which is the shape `hbarrier` asks for.
- `exists_global_regProfileRhsZeroSolution_unconditional` — **the theorem this packet exists for.**
  For every admissible datum there is one field on all of `R` taking the datum at `t = 0`, with
  continuous velocity fibres, satisfying `eq:reg-profile` at `alpha = 0` at every real time as a
  two-sided `HasDerivAt`, and obeying
  `EnvBound q0 (Limit.barrierConst d h_eps q0 (glueIndex t) C_W gamma S_{f0} S_in N_in) (C t)`
  at every time. No barrier hypothesis.

## Mathematical role

Before this module the repository's global statement for `eq:reg-profile` was an implication whose
antecedent — the a-priori bound of `prop:P00-continuation` — nobody had proved. The P20 barrier
packet proved it (items 1-11, `Barrier/L2Class.lean` through `Barrier/Main.lean`), and GATE P20-C
branch (C-i') reshaped `hbarrier` so that what was proved is what is asked for. This module is the
two-line consequence.

⚠ **It is still not `Limit.RegProfileSolution`.** Inhabiting that structure needs `hvel` and `heqn`
over the whole `alpha`-range; what is here is their `alpha = 0` shadow
(`DEC-P20-moment-construction`). The graded (`Hi`) and Gevrey chains still carry `hbarrierHi`, and
nothing here closes them.

## Compatibility notes

- **The clamp is a real obligation, not bookkeeping, and it is disclosed.**
  `Limit.exists_global_regProfileRhsZeroSolution_of_barrier` asks its grading for `Monotone B` —
  on all of `R` — while `Limit.barrierConst` is monotone in the horizon only on `[0, infinity)`:
  below `0` the streaming factor `(1 + sigma)` changes sign and `Limit.shearEnvConst` turns around,
  because `Limit.regModeWeight` grows with `|sigma|`. Since `hbarrier` is applied only at
  `sigma >= 0` and the conclusion is read only at `(Limit.glueIndex t : R) >= 0`, no value below
  `0` is ever used, so `barrierGrade` clamps. **The conclusion of the headline is stated at
  `barrierConst` itself, not at `barrierGrade`**, so the clamp weakens nothing that is claimed.
- **What is hypothesized here and what is not.** The hypothesis list is: `0 < eps`,
  `(d : R) < q0`, the potential's decay and positivity of `C_W`, `gamma >= 1`, conjugate symmetry
  of `W-hat`, the equilibrium's envelope at order `q0 + 1` and its continuity and conjugate
  symmetry, and the datum's envelope, continuity, conjugate symmetry and `L^2` size. Nothing about
  a barrier.
- **The monotonicity lemmas live here rather than in `Barrier/EnvGrowth.lean`**, where
  `Limit.barrierConst` and its positivity lemma are defined. They are consumed only by this module,
  and keeping them here left `EnvGrowth.lean` untouched by this invocation.

## Downstream users

None yet. `LandauDamping/All.lean` imports this module, and
`LandauDamping/Meta/AxiomsAudit.lean` probes
`exists_global_regProfileRhsZeroSolution_unconditional` — that probe is the gate that keeps the
discharge from resting on an axiom hole.

## Deferred tasks

- `MATH-P20-apriori-barrier` — its **order-`0`** form is **discharged** here. It stays open for the
  graded (`Hi`) and Gevrey chains, whose `hbarrierHi` is a strictly different statement that
  `hbarrier` does not imply.
- `DEC-P20-barrier-local-boundedness` — **closed** by the landing this module rests on
  (GATE P20-C branch (C-i'), 2026-08-29: `hbarrier` gained the a-priori local envelope slot, free
  at all three call sites, which is what made the composition typecheck).
- `DEC-P20-barrier-local-boundedness-graded` — **filed here, still open, but its SHAPE half is
  done** (restated 2026-08-29, later the same day). `hbarrierHi` in
  `Limit/Existence/{ExtendHi,ContinuationHi}.lean` now carries the graded (C-i') slot,
  `∃ S : ℕ → ℝ, ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (S (∑ β)) (momentOf w t β)` — free at all three
  applications, as here. What remains open is the graded barrier **estimate** itself (the P20
  blueprint's unwritten items 12–20), which `Limit.barrier_regProfileRhsZero` does not give: that
  theorem bounds the field, i.e. the order-`0` moment alone, and says nothing at any `β ≠ 0`. The
  two `Gevrey/*Hi.lean` files also still lack the slot (`DEC-P20-gevrey-chain-red-build-2`).
- `DEC-P20-barrier-horizon-uniform` — the graded and Gevrey layers' regrading, unaffected here.
- `DEC-P20-moment-construction` — `alpha != 0`, hence `Limit.RegProfileSolution`.
- `MATH-P20-barrier-q0-threshold` — binds here, through the whole barrier chain.
- `MATH-P08-Wreal` — carried as explicit conjugate-symmetry hypotheses on `W-hat`, on `f0` and on
  the datum.
- `MATH-P20-envelope-not-xlow` — the bridge to the `X_*` statement the label makes.
