---
module_path: LandauDamping/RegularizedVP/LocalExistence.lean
import_path: LandauDamping.RegularizedVP.LocalExistence
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00b-xast-continuation
alignment:
  - label: prop:P00B-local-existence
    declaration: regularizedVP_localSolution
    status: partial
    divergence: >
      Conditional on the assumed bundle `E` (`ass:P00B-imported-estimates`), which
      Stage 7 never instantiates. Two further differences, both deliberate. The
      paper's `unique f ∈ C¹([0,τ]; X_*)` is rendered as `ContDiffOn ℝ 1 f (Icc 0 τ)`
      plus an explicit `EqOn`-on-`Icc` uniqueness clause rather than a literal `∃!`
      over `ℝ → X_*` -- the literal form is *unprovable*, since a solution may take
      arbitrary junk values off `[0,τ]`, and `(∗)` states uniqueness the same way.
      And the existence time is `min T (localTime E (max R 1))` where the paper
      offers `min(T, 1/(2·L_{ε,T,2R+1}))`; both are positive functions of `ε`, `T`
      and the datum bound alone, which is all the proposition requires ("`τ` may be
      chosen as a positive function of ..."), but the Lean witness uses the
      Lipschitz radius `2R'+2` rather than `2R+1` and carries a `+1` guard on the
      constant so that `τ > 0` survives a vanishing Lipschitz constant.
tags:
  - regularized-vp
  - local-existence
  - picard-lindelof
  - uniqueness
  - abstract-ode
  - first-exit-bootstrap
  - landau-damping
---

# L6 — local existence and uniqueness for `NL_ε`, and the `(∗)` predicate

`prop:P00B-local-existence` and the uniform-local-existence predicate that the
continuation criterion consumes. Stage 7 slice 4.

## Main definitions

- `nlConst` — the L5 Lipschitz/growth constant at the **Lipschitz radius** `2R+2`,
  extracted by `Classical.choose`. The slack over the *confinement* radius `2R+1` is what
  the uniqueness argument needs. Made total in `R` by a `dite` guard.
- `localTime` — the local existence time `min T (1/(2(nlConst E R + 1)))`, a function of
  `R` **alone**: base-point and datum independent, which is exactly what
  `UniformLocalExistence` demands.

## Main theorems

- `nlConst_nonneg`, `nlConst_spec` — nonnegativity, and the defining property (the L5
  bound at radius `2R+2`).
- `localTime_le`, `localTime_pos`, `localTime_nonneg` — `≤ T`; `> 0` given `0 < T`;
  `≥ 0` given only `0 ≤ T`, which is the version the interval-membership argument needs.
- `picard_mul_max_le` — the Picard interval-length condition
  `((nlConst+1)(2R+2))·localTime ≤ R+1`, i.e. `τ ≤ a/L`.
- `closedBall_subset_normLe`, `normLe_subset_closedBall` — the two inclusions
  `closedBall x₀ (R+1) ⊆ {‖·‖ ≤ 2R+1} ⊆ closedBall 0 (2R+2)` giving the strict interior
  slack.
- `regularizedVP_isPicardLindelof` — **the Picard–Lindelöf core**, base-point parametric.
  All four `IsPicardLindelof` fields discharged from L5 plus the scalar spine.
- `regularizedVP_solution_exists` — existence of a solution with `w t₀ = x₀`, from
  Mathlib's `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`. The conclusion
  is *definitionally* `AbstractODE.IsSolutionOn`.
- `isSolutionOn_hasDerivWithinAt_Ici` — the one-sided right-derivative form Mathlib's
  uniqueness theorem consumes.
- `regularizedVP_solution_confined` — **the crux**: a-priori confinement `‖w t‖ ≤ 2R+1`
  of *any* solution, by a first-exit/continuity bootstrap.
- `regularizedVP_solution_unique` — **unconstrained** local uniqueness on the interval.
- `regularizedVP_uniformLocalExistence` — **the `(∗)` deliverable**,
  `AbstractODE.UniformLocalExistence E.NL T`.
- `regularizedVP_localSolution` — **L6** (`prop:P00B-local-existence`): a local `C¹`
  solution on `[0,τ]` with the datum, unique among solutions with that datum.

## Mathematical role

The bridge from the estimates to the dynamics. `regularizedVP_uniformLocalExistence` is
the hypothesis of `AnalysisBase`'s `banachContinuationOfBounded`, so slice 6 turns it plus
an a-priori bound into global existence; `regularizedVP_localSolution` is the
packet-facing surface.

This is also where slice 1's work is *used* rather than merely proved: Mathlib's Picard
machinery needs `[CompleteSpace (Xast d M)]`, which is `instCompleteSpaceXast`, and
`[NormedSpace ℝ (Xast d M)]`, free from the carrier's `InnerProductSpace ℂ` via
`NormedSpace.complexToReal`. `prop:P00B-Xast-Hilbert` is cited by the paper's own proof
for exactly this reason.

## The crux, and why it is proved for *any* solution

`regularizedVP_solution_confined` establishes `‖w t‖ ≤ 2R+1` for **any** solution on
`[t₀,b]` with the given datum, not just the constructed one. That generality is what makes
the uniqueness clause *unconstrained*: the competitor `w'` in
`regularizedVP_solution_unique` carries no a-priori bound, yet both solutions are pinned
inside the ball on which the field is Lipschitz, so no clopen globalization is needed.

The argument is a first-exit bootstrap. Let `c` be the supremum of the good prefix
`{u ∈ [t₀,b] | ‖w·‖ ≤ 2R+1 on [t₀,u]}`. The bound holds on the *closed* `[t₀,c]` — below
`c` by sup approximation, at `c` by `ContinuousWithinAt.closure_le` over `Ico t₀ c`. The
mean-value inequality then gives `‖w c − x₀‖ ≤ C(c − t₀)` with
`C = (nlConst+1)(2R+2)`. If `c < b` then `c − t₀ < localTime`, so
`C(c−t₀) < C·localTime ≤ R+1` **strictly** — and strictness is the whole point, because it
forces `‖w c‖ < 2R+1`, after which continuity extends the good prefix past `c`,
contradicting `c = sSup`. Hence `c = b`.

## Where the ODE theory comes from — a pure re-point

`AbstractODE.{IsSolutionOn, UniformLocalExistence}` are `AnalysisBase`'s, and the module
is **byte-identical** to the migration source's own `AbstractODE/BanachContinuation.lean`
— verified by `diff`, with both repos pinned at Mathlib `5e932f97dd` (v4.29.1). So this
slice re-points one import prefix (`PDE.FunctionalAnalysis.…` →
`AnalysisBase.FunctionalAnalysis.…`), keeps the same `AbstractODE` namespace and the same
declaration names, and changes nothing else. The Picard–Lindelöf machinery itself is
Mathlib's.

## Labels deliberately not claimed

- `eq:P00B-ODE` — the Cauchy problem `∂ₜf = NL_ε(t,f)`, `f(0) = f_{ε,in}`. Its realizing
  declaration is `AnalysisBase.AbstractODE.IsSolutionOn`, which lives outside this repo's
  formalization index, so there is no local declaration to cite. Both
  `regularizedVP_localSolution` and `regularizedVP_uniformLocalExistence` are stated over
  it.
- `(∗)`, the uniform-local-existence property, carries no `\label` of its own — it is
  inline prose inside `lem:P00B-continuation-abstract`. `regularizedVP_uniformLocalExistence`
  proves it for `NL_ε`; the abstract lemma itself is `banachContinuationOfBounded` in
  `AnalysisBase`, consumed in slice 6.

## Downstream users

`GlobalExistence.lean` (slice 6) consumes `regularizedVP_uniformLocalExistence` as the
`(∗)` hypothesis of the continuation theorem; the capstone consumes
`regularizedVP_localSolution` and `localTime`.

## Compatibility notes

- Imports `AnalysisBase.FunctionalAnalysis.AbstractODE.BanachContinuation` and
  `LandauDamping.RegularizedVP.LocalLipschitz`. The source's two explicit
  `Mathlib.Analysis.ODE.*` imports are dropped as redundant — `Carrier/Weight.lean`
  imports `Mathlib` wholesale.
- **Verbatim port** of `PDE/Kinetic/RegularizedVP/LocalExistence.lean` at TestProject tag
  `phase4-reference` (`d806e17`). Statements and proofs unchanged.
- Two mechanical adaptations to this repo's linters, neither touching a statement: the
  three raised `maxHeartbeats` (800000, 1600000, 800000, 1600000) now carry justification
  comments, and four `show` tactics that change the goal are `change` (the source used
  `show`; this repo lints for it). The remaining `show`-linter warnings in the build output
  come from `AnalysisBase`'s `BanachContinuation.lean` and are pre-existing there.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `prop:P00B-local-existence` stays `partial` while the bundle is assumed; see the
  `Field.lean` page.
