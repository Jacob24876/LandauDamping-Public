---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentEquation.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentEquation
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:unreg-profile
    declaration: EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep
    status: partial
    divergence: "The pointwise `HasDerivAt` form of `eq:unreg-profile` is obtained on the open horizon interval `t` in `(0,T)` rather than at every `0 <= t`, at the truncated moment range `|gamma| + 1 <= N` with `N + q <= floor P.m` rather than at every multi-index, and under two hypotheses on the equilibrium's higher velocity moments (`hf0bd`, `hf0line`) that `Limit.EquilibriumClass` does not supply."
  - label: eq:unreg-profile
    declaration: EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on
    status: partial
    divergence: "As `hasDerivAt_limitMomentRep`, with the retained set truncated to `multiIndexLeDeg d mtr` and the parameter budget `mtr + 1 + q <= floor P.m`."
  - label: eq:unreg-profile
    declaration: EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_trace
    status: partial
    divergence: "As `hasDerivAt_limitMomentRep`, with the moment range fixed at `|gamma| <= floor (d/2) + 1` and the parameter budget correspondingly fixed at `floor (d/2) + 2 + q <= floor P.m`."
tags:
  - epsilon-limit
  - velocity-moments
  - equation
  - uniqueness
---

# `UnregProfileSolution.heqn` at the `ε` limit, at every truncated retained moment

## Main definitions

- `momentTraceOrder` — `q_trace = ⌊d/2⌋ + 1`, the smallest admissible Sobolev trace order and, by the sixth R9 attempt's arithmetic, the whole moment range the truncated energy argument reads.

## Main theorems

- `lt_two_mul_momentTraceOrder` — `d < 2·q_trace` in every dimension.
- `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep` — **R9 item (c)**: `eq:unreg-profile` at the `ε` limit at every retained moment with `|γ| + 1 ≤ N`, `N + q ≤ ⌊P.m⌋`, `d < 2q`, at every interior horizon time.
- `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_heqn_shape` — the shape match against `UnregProfileSolution.heqn`'s body, transcribed verbatim and discharged by a direct application.
- `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_trace` — the same at the truncation order `q_trace = ⌊d/2⌋ + 1`.
- `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on` — the same quantified over `multiIndexLeDeg d mtr`, the shape the truncated energy argument reads.

## Mathematical role

`MATH-R9-limit-class-membership`'s 2026-09-05 restatement lists three remaining obstacles to R9,
of which (c) — the per-moment equation at `α ≠ 0` — is the entry's own "still the hardest".
Before this module only `α = 0` was landed
(`EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep`); there was no `hasDerivAt_limitMomentRep` at
all.

The content is not the algebra of the right-hand side, which the naming identity already forces,
but two facts that are genuinely analytic and were the reason five prior attempts stopped here:
that `∂_η` passes the shear `tsum` (`HkmClass/RhsLineDeriv.lean`, discharging
`MATH-P10-shear-momentderiv`'s interchange license in this setting), and that `∂_t` commutes with
`∂_η` on a family known to be only finitely differentiable
(`HkmClass/EquationDeriv.lean`, by a uniform-convergence argument in the difference-quotient step
rather than by Duhamel).

## Downstream users

None yet. The intended consumer is the truncated energy/Grönwall argument of
`MATH-R9-order-zero-gronwall`, which needs `henergy` at every `|α| ≤ q_trace` and reaches it from
`heqn` by pairing (`Limit/CauchyRepair/Uniqueness.lean`'s `sq_xlowNorm_hasDerivAt` chain).

## Compatibility notes

Three restrictions travel with the result and none of them is new mathematics:

* the **open** horizon interval `(0,T)`, inherited verbatim from the `α = 0` equation —
  `MATH-P15E-pointwise-equation-endpoints`, and `PointwiseEquation.lean`'s "The interval,
  disclosed". `unreg_cauchy_stability`'s `henergy` slot quantifies over the closed `[0,T]`, so the
  gap is exactly the two endpoints and is unchanged from the `α = 0` case;
* the **truncated** moment range, which is item (b) of `MATH-R9-limit-class-membership` and is a
  saving rather than a loss: the sixth attempt's arithmetic shows `q_trace` is all the truncated
  energy argument reads;
* the two **equilibrium** hypotheses `hf0bd`, `hf0line`, which are conditions on the datum and are
  satisfied by every Gaussian equilibrium. They are new to this packet and are recorded as
  `MATH-R9-equilibrium-higher-moments`.

## Deferred tasks

`MATH-R9-limit-class-membership` items (a) — `hareg` at the limit, i.e. the `S3RegX` finitization —
and (b) — the moment-range re-parametrization of `UnregClass`/`HkmSolution` — remain open, so R9
still does not close on this module alone. `MATH-R9-equilibrium-higher-moments` was filed here.

**`MATH-R9-equilibrium-higher-moments` is CLOSED as of 2026-09-06**, by
`_formalization/r9_equilibrium_moments_wire.blueprint.md`, and the closure does **not** change any
statement on this page. `hf0bd` and `hf0line` still stand on all four theorems here, and that is
correct: an arbitrary `Limit.EquilibriumClass` equilibrium is only exponentially localized and
genuinely need not have controlled higher velocity moments. What closed is the entry's own residual
— locked semantic decision 10 already commits `f0` to being Schwartz-class, and both hypotheses are
now *proved* at R3's Schwartz-built equilibrium
(`Limit/EquilibriumBridge/SchwartzHigherMoments.lean`) and *discharged* from the statements here in
`HkmClass/MomentEquationSchwartz.lean`'s `..._of_schwartz` siblings, which the public assembly's
own equilibrium satisfies. The one bookkeeping residual, that
`Limit.exists_publicVlasovSolution` proves the required equality internally without exporting it,
is `MATH-R9-public-schwartz-equilibrium-export`.
