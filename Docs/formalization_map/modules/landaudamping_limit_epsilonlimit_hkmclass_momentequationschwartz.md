---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/MomentEquationSchwartz.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.MomentEquationSchwartz
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:unreg-profile
    declaration: EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_of_schwartz
    status: partial
    divergence: "The pointwise `HasDerivAt` form of `eq:unreg-profile` is obtained on the open horizon interval `t` in `(0,T)` rather than at every `0 <= t`, and at the truncated moment range `|gamma| + 1 <= N` with `N + q <= floor P.m` rather than at every multi-index. The two equilibrium hypotheses `hf0bd`, `hf0line` of `hasDerivAt_limitMomentRep` are gone, at the cost of assuming the setup's equilibrium is the Schwartz-built family `Limit.analyticMomentFamilyOfSchwartz`."
  - label: eq:unreg-profile
    declaration: EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on_of_schwartz
    status: partial
    divergence: "As `hasDerivAt_limitMomentRep_of_schwartz`, with the retained set truncated to `multiIndexLeDeg d mtr` and the parameter budget `mtr + 1 + q <= floor P.m`."
tags:
  - epsilon-limit
  - velocity-moments
  - equation
  - equilibrium
  - schwartz
---

# The per-moment equation at a Schwartz-class equilibrium — `hf0bd`/`hf0line` discharged

## Main theorems

- `EpsilonLimitSetup.norm_f0_le_of_schwartz` — `hf0bd` at a setup whose equilibrium is
  `Limit.analyticMomentFamilyOfSchwartz g`.
- `EpsilonLimitSetup.hasDerivAt_f0_line_of_schwartz` — `hf0line` at the same setup.
- `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_of_schwartz` — **R9 item (c) with the two
  equilibrium hypotheses gone**: `eq:unreg-profile` at the epsilon limit at every retained moment
  with `|gamma| + 1 <= N`, `N + q <= floor P.m`, `d < 2q`, at every interior horizon time.
- `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on_of_schwartz` — the same quantified over
  `multiIndexLeDeg d mtr`, the shape the truncated energy argument reads.
- `EpsilonLimitEquationSetup.unregProfileSolutionOn_limit_of_schwartz` — items (b1)/(b2)'s
  inhabitation of `Limit.UnregProfileSolutionOn` at the reduced bundle, unconditionally on the
  equilibrium side.

## Mathematical role

Register entry `MATH-R9-equilibrium-higher-moments` records that
`EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep` carries a sup bound and a one-step naming
identity for the equilibrium's higher velocity moments, because `Limit.EquilibriumClass` controls
`f0hat` and its first derivative only. The entry's own reconsideration adds that this is not a
second open decision beside `MATH-R9-limit-class-membership` finding 1: locked semantic decision 10
already commits `f0` to being Schwartz-class, for exactly the reason `hf0bd`/`hf0line` need, so
what remained was wiring.

That is what this module is. `EquilibriumBridge/SchwartzHigherMoments.lean` proves both facts at
`Limit.analyticMomentFamilyOfSchwartz`; here each theorem of the `hf0bd`/`hf0line`-carrying chain
is restated with those two hypotheses replaced by the single equality
`D.f0 = analyticMomentFamilyOfSchwartz g`. That equality is not an extra assumption in practice:
`Limit.exists_publicVlasovSolution` (`Book/PublicAssembly/Existence.lean`) builds its
`Limit.EpsilonLimitEquationSetup` at precisely that equilibrium and proves the equality internally,
as `hf0eq`.

## Downstream users

None yet — as for `HkmClass/MomentEquation.lean` and `HkmClass/SolutionOnLimit.lean`, whose
statements these restate. The intended consumer is the truncated energy/Gronwall argument of
`MATH-R9-order-zero-gronwall`.

## Compatibility notes

Nothing is weakened and nothing new is claimed about an arbitrary `Limit.EquilibriumClass`
equilibrium: `EquilibriumClass` still does not control the higher moments, and the general
statements in `HkmClass/MomentEquation.lean` and `HkmClass/SolutionOnLimit.lean` still carry
`hf0bd` and `hf0line`. What changes is that the equilibrium the public assembly produces discharges
them.

The other two restrictions of item (c) are untouched and are recorded elsewhere: the **open**
horizon interval `(0,T)` (`MATH-P15E-pointwise-equation-endpoints`) and the **truncated** moment
range (item (b) of `MATH-R9-limit-class-membership`).

`unregProfileSolutionOn_limit_of_schwartz` carries no `alignment:` row for the same reason its
unwired sibling on `landaudamping_limit_epsilonlimit_hkmclass_solutiononlimit.md` carries none: it
inhabits a solution *concept* of this repository's own making, not a labelled source statement.

## Deferred tasks

- `MATH-R9-public-schwartz-equilibrium-export` — filed here. The equality
  `D.f0 = analyticMomentFamilyOfSchwartz f0` that every `..._of_schwartz` statement asks for is
  proved inside `Limit.exists_publicVlasovSolution` as `hf0eq`, but is not a conjunct of its
  existential (nor of `Limit.thm_MV_public`), so a consumer must instead read the sixth conjunct of
  `Limit.exists_epsilonLimitEquationSetup_of_classes`. Adding the conjunct edits a landed public
  statement and there is no consumer yet, so it was deliberately not done in this packet.
- `MATH-R9-limit-class-membership` items (b) and (b3) remain open; this module touches only (b4).
- The equilibrium-side `Limit.UnregClass` fields `hf0meas`, `hf0fin`, `hf0bound` are the same
  family as (b4) and are **not** discharged here — they are conditions on the datum's
  measurability, finiteness and `X_mid` size, not on its velocity moments, and no `UnregClass` at
  the limit exists to carry them yet.
