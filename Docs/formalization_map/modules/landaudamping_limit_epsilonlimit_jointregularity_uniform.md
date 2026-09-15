---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/Uniform.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.Uniform
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - gevrey
  - uniform-constants
---

# One Gevrey constant for the whole horizon

## Main theorems

- `lam_le_lam_of_le` — **the Gevrey radius `λ†` is antitone**: it is the tail integral `λ_∞ + aδ∫_t^∞⟨u⟩^{-1-a}` of a strictly positive integrand, so enlarging the tail can only increase it. Stated for all real `t ≤ t'`; no sign restriction.
- `gevreySupConst_le_zero` — the Gevrey sup amplitude is largest at the initial time on `[0,∞)`, from `Csup_mono_mu` (monotone in the rate) composed with the antitonicity of `λ†`.
- `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon` — **the decay bound of `limitCoeffRep` at a pair of constants that does not mention `t`**: `‖â₀(t,k,η)‖ ≤ gevreySupConst d P 0 M · e^{−λ†(T)⟨k,η⟩^{P.s}}` at every `t ∈ [0,T]`.
- `EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon` — the same, packaged as membership of `HasMixedGevreyDecay` at the single pair `(gevreySupConst d P 0 M, lam P T)`.

## Mathematical role

Stage 2a of `_formalization/r8_classical_reconstruction.blueprint.md`. It removes the one
obstruction Stage 1 left in the time direction, and it removes it with **no new estimate**.

Stage 1's `EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep` produces the pair
`(gevreySupConst d P t M, lam P t)`, both of whose entries move with the time. Every Stage-1
statement fixes the time first, so that was enough there; but a uniform-convergence or
dominated-convergence argument in `t` needs a *single* majorant, and a family of per-time instances
supplies none. AGENTS.md's "constants uniform-by-type" rule says the same thing structurally: a
constant a `t`-quantifier ranges over must be bound outside that quantifier.

Both parameters are monotone in the favourable direction on `[0,T]` — the rate decreases, the
amplitude increases — so the pair `(gevreySupConst d P 0 M, lam P T)` dominates every per-time
pair simultaneously. That is the whole content.

## Downstream users

`JointRegularity/Continuity.lean` (joint `C⁰_{t,x,v}`), `JointRegularity/SpaceDeriv.lean` (joint
continuity of the space derivative in `(t,x,v)`) and `JointRegularity.lean`. Every statement of
R8 Stage 2 that quantifies over the time reads this module and not Stage 1's per-time instance.

## Compatibility notes

**`Csup_mono_mu` is reused, not re-proved.** Its `0 ≤ μ` hypothesis (gained by P14 item 18) is
discharged from `lam_pos`, as at its other call site in `Gevrey/Density/Profiles.lean`. The
docstring there already says it exists so that a single `τ`-independent constant can be named;
this is a second instance of exactly that use.

**The horizon-uniform bound is weaker at each individual time** than Stage 1's — a larger amplitude
and a slower rate. Nothing is lost: `HasMixedGevreyDecay` is the same class at a different pair, so
every Stage-1 consequence holds verbatim off the uniform instance.

**`lam_le_lam_of_le` is a parameter fact, not an R8 fact.** It lives here rather than in
`Parameters.lean` only because that file is shared and this packet had no reason to touch it; if a
second consumer appears, moving it up is the right call.

**Off the horizon the bound is vacuous.** `limitCoeffRep` is totalized by zero outside `[0,T]`, so
the inequality holds there but says nothing about a limit.

## Deferred tasks

None.
