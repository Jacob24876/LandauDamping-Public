---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseEquation.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseEquation
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:unreg-profile
    declaration: EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep
    status: partial
    divergence: "The pointwise `HasDerivAt` form of `eq:unreg-profile` is proved only at the zeroth velocity moment `alpha = 0`, and only at the interior times `t` of the horizon `(0,T)` rather than at every `0 <= t`; every other retained `alpha` keeps `IsClosedFiniteMomentEquationOn`, unchanged and unweakened. No hypothesis beyond the already-accepted `EquilibriumClass` is added: the equilibrium sup bound is `EquilibriumClass.norm_f0_zeroMode_le`, i.e. `ass:P10a-analytic` read at the zero mode."
tags:
  - epsilon-limit
  - nonlinear
  - equation
  - uniform-convergence
---

# `eq:unreg-profile` at the canonical representative, at `α = 0`

## Main theorems

- `norm_gradVCoeff_zero_le_of_fibre_sup` — the background multiplier is bounded by `‖ξ‖` times the
  equilibrium fibre's sup bound; the plain-sup form of the landed `norm_gradVCoeff_zero_le`, which
  states the same estimate from an `EnvBound` envelope.
- `EpsilonLimitSetup.tendstoUniformlyOn_regBg` — the background (linear) term of `eq:reg-profile`
  passes to the limit **uniformly on the horizon**: `PointwiseLinear.lean`'s frozen-time
  `regBg_zero_tendsto` upgraded, using the homogeneous collapse and the field's uniform
  convergence.
- `EpsilonLimitSetup.tendstoUniformlyOn_regProfileRhs` — **Stage D′, item 10**: the whole
  right-hand side of `eq:reg-profile` at the zeroth moment converges uniformly on the horizon to
  the right-hand side of `eq:unreg-profile` at the canonical representative.
- `EpsilonLimitSetup.regProfileRhs_tendsto` — item 10 at a frozen time, the form the plan's
  dominated-convergence step would have consumed.
- `EpsilonLimitSetup.hasDerivAt_limitCoeffRep` — **Stage D′, item 14, the packet's deliverable**:
  `HasDerivAt (fun s => limitCoeffRep s k η) (unregProfileRhs W f⁰ t (fun _ => limitCoeffRep t) 0 k η) t`
  at every interior horizon time.
- `EpsilonLimitSetup.hasDerivAt_limitCoeffRep_heqn_shape` — **Checkpoint D′**: the body of
  `UnregProfileSolution.heqn`, transcribed verbatim at `α = 0` and at any family `a` equal to
  `fun s _ => limitCoeffRep s`, is discharged by a direct application of the previous theorem — no
  rewriting, no `convert`, no sign adjustment.  It exists so that a later assembly stage cannot
  mistake a near-miss for a match.
- `EpsilonLimitEquationSetup.norm_f0_zeroMode_le` — the equilibrium sup bound `hf0sup`, discharged
  from the setup's own `equil` field (`Limit.EquilibriumClass`) via
  `EquilibriumClass.norm_f0_zeroMode_le`.
- `EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep` — **the deliverable with the equilibrium
  hypothesis discharged**: the same `HasDerivAt`, with no sup-bound argument, at every interior
  horizon time.  This is the declaration the assembled record's `zeroMomentPointwiseEqn` field is
  populated from, and the primary declaration of the `eq:unreg-profile` row above.

## Mathematical role

Stage D′ of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`: the limiting profile
equation as a literal pointwise `HasDerivAt`, in exactly `UnregProfileSolution.heqn`'s shape, at
the density-generating moment.

**The route is not the plan's, and the deviation is a strengthening of the proof, not a weakening
of the statement.** The plan's items 11–13 pass `EpsilonLimitEquationSetup.regDuhamel` to the limit
by scalar dominated convergence and then apply FTC-1.  FTC-1 needs the limiting integrand to be
**continuous in time**, and that continuity is not available: the limiting right-hand side
evaluates the representative at points that move with the time (`â₀(s, ℓ, s·ℓ)` in the field trace,
`â₀(s, k−ℓ, η−s·ℓ)` in the shear), so it needs joint continuity of `(s, η) ↦ â₀^ε(s, k, η)`, while
`RegClass` supplies smoothness in `η` at frozen `s` (`hareg`) and differentiability in `s` at
frozen `η` (`heqn`) — separate continuity, which is not joint continuity — and no equicontinuity in
`η` is available, because the moment hierarchy stops at `⌊m⌋` and `RegClass.hq : d < 2⌊m⌋` is
already tight at `α = 0`.  `hasDerivAt_of_tendstoUniformlyOn` needs no continuity at all, so every
convergence in this stage is stated as `TendstoUniformlyOn` on `[0,T]` instead.  Items 11–13 of the
plan are thereby made unnecessary rather than weaker: the conclusion is the same `HasDerivAt`,
obtained without ever integrating.

## Compatibility notes

**The equilibrium sup bound — investigated at Stage E′, and discharged.** `hf0sup :
∀ ξ, ‖f̂⁰₀(0, ξ)‖ ≤ K` is genuinely *not* a consequence of `RegClass`: that bundle controls the
equilibrium only in `L²` (`hf0`, `hf0bound`, `hf0boundOne`) and carries an `S3RegX` regularity
bundle for the **solution** fibre (`hS3`) but none for the equilibrium fibre, which is exactly what
`FieldTrace.fiber_sup_le_moment_sum_on` would need to convert `hf0boundOne` into a sup bound.  The
hypothesis is also unavoidable on any route, not an artifact of the uniform-convergence proof: the
background term `𝓕_ε[â₀]·(∇_v f̂⁰)₀` evaluates `(∇_v f̂⁰)₀` at the moving point `η − s·k`, so the
plan's dominated-convergence route needs the same bound to build its dominator.

It **is**, however, a consequence of the project's equilibrium admissibility class,
`Limit.EquilibriumClass` (`ass:P07-f0` + `ass:P10a-analytic` + `eq:P10a-star`), which the headline
theorem already quantifies over: `hf0dec` is `‖f̂⁰(η)‖ ≤ C_{f⁰}e^{−λ₀‖η‖}`, `hf0hat` identifies the
velocity fibre with `f0 0 0` with no transform and no `2π`, and `EquilibriumClass.norm_f0_zeroMode_le`
composes the two.  `EpsilonLimitEquationSetup` therefore carries that class (field `equil`), and the
`EpsilonLimitEquationSetup`-level statements of this module — the ones the assembled record consumes
— carry **no** sup-bound hypothesis.  The class has a nondegenerate witness in this repository
(`Limit.equilibriumClass_gaussian`, `Limit/AdmissibleWitness.lean`), so this is not a vacuity trade.
`MATH-P15E-equilibrium-fibre-sup` is closed by this route.

The `hf0sup` argument is kept on the `EpsilonLimitSetup`-level theorems deliberately: those are
statements about the compactness data alone, which mentions no equilibrium class.

**The interval — investigated at Stage E′, and narrowed to `t = 0`.** The equation is proved on the
**open** interval `(0,T)`.  `limitCoeffRep` is the canonical representative on `[0,T]` and is
totalized by zero outside it, so a two-sided `HasDerivAt` at `t = 0` or `t = T` is false for the
totalization and is not a statement about the limit at all.

The right endpoint is not a real restriction: `Main.lean`'s
`GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil` puts **every** `t > 0` strictly
inside the horizon `⌈t⌉ + 1`, so the equation holds at every positive time of the global family.
`t = 0` is a real restriction, and the comparison against the already-landed
`RegProfileSolution.heqn` (which does reach `t = 0`) is exact: the P20 Picard construction
(`Limit/Existence/MomentEqn.lean`, `momentOf_picardLimitZero_hasDerivAt`) solves on a **two-sided**
window `(t₀ − r, t₀ + r)` with `0` in its interior, so `0` is not a boundary point of its domain.
The `ε`-limit has no such window — `RegClass.hbound`, `reg_cauchy_uniform` and hence the whole
sup-norm Cauchy estimate are stated on `Icc 0 T` — so nothing controls the regularized moments at
negative times, and no two-sided derivative at `0` is provable without widening that landed class.
Register entry: `MATH-P15E-pointwise-equation-endpoints`, narrowed to `t = 0`.

**Scope: `alpha = 0` only**, the locked, human-approved scope of the replan's DECISION section.
The `alignment:` row above must not be read as closing `eq:unreg-profile`: at every retained
`alpha ≠ 0` the equation notion remains `IsClosedFiniteMomentEquationOn`, unchanged and
unweakened, and `main_theorem_audit_readiness.md` §3 clause 2 still needs the matching update the
replan's DECISION section flags (not this packet's job to edit that document).

## Downstream users

`EpsilonLimit/Main.lean`: the `zeroMomentPointwiseEqn` field of `FiniteMomentGevreyLimitOn` is
populated from `EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep`, and the global-horizon
theorems restate it at every `t > 0`.

## Deferred tasks

- `MATH-P15E-equilibrium-fibre-sup` — **closed at Stage E′**, by
  `EquilibriumClass.norm_f0_zeroMode_le` and the `equil` field of `EpsilonLimitEquationSetup`.
- `MATH-P15E-pointwise-equation-endpoints` — **narrowed at Stage E′ to `t = 0`**. The right
  endpoint is removed by the global-horizon assembly; the initial time needs the `ε`-limit's
  Cauchy estimate on a two-sided window, i.e. a change to `RegClass`.
- `MATH-P15E-nonlinear-graph-identification` — **narrowed at Stage E′ to `alpha ≠ 0`**; the
  `alpha = 0` half is closed by this module, recorded as
  `MATH-P15E-zero-moment-pointwise-equation-closed`.
