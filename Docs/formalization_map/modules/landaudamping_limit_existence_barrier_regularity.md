---
module_path: LandauDamping/Limit/Existence/Barrier/Regularity.lean
import_path: LandauDamping.Limit.Existence.Barrier.Regularity
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20
  - barrier
  - existence-theory
  - regularity
---

# `LandauDamping/Limit/Existence/Barrier/Regularity.lean`

P20 barrier, the enabling step between items 8 and 9: **the regularity a barrier solution needs,
derived from its own Duhamel identity**.

Item 8 (`Limit.sq_mixedL2Norm_hasDerivAt_of_duhamel`) takes the pointwise time derivative

    d/ds (w s k eta) |_{s=t}  =  R_eps[f0](t, w t)(k, eta)

as a hypothesis, because the landed producer `Limit.hasDerivAt_of_duhamel` consumes a full
`Limit.RegIterZero` class. This module supplies that class — and hence the hypothesis — from the
data the barrier's quantified `w` actually carries, plus one uniform envelope bound.

## Main theorems

- `envBound_regProfileRhsZero_of_envBound` — a curve with a uniform envelope on the window has a
  vector field with a uniform envelope on the window, at item 4's affine constant. Items 1 and 4
  composed at every time of the window at once.
- `regIterZero_of_duhamel` — **GATE C(C-i)'s two slots plus one uniform envelope bound ARE
  `Limit.RegIterZero` membership**, with the Lipschitz constant equal to the vector field's own
  envelope constant.
- `hasDerivAt_of_duhamel_of_envBound` — item 8's `hderiv` hypothesis, produced: the pointwise
  two-sided derivative at every interior time of the window.
- `envBound_of_envBound_interior` — an envelope bound valid at every interior time of the window is
  valid at every time of it, by a uniform time modulus. This is what carries item 10's
  conclusion from the open window, where the differential machinery lives, to the closed one that
  `prop:P00-continuation` states. **Generalized in place 2026-08-29** (blueprint §10 item 20, GATE
  P20-F branch (F-i)) — see Compatibility notes.

## Mathematical role

`Limit.hasDerivAt_of_duhamel` is `intervalIntegral.integral_hasDerivAt_right`, which needs three
things at the point of differentiation: interval-integrability of the Duhamel integrand (GATE
C(C-i)'s second slot outright), a `StronglyMeasurableAtFilter`, and continuity of the integrand at
the point. The last two both come from `Limit.continuousOn_regProfileRhsZero_time`, and that is
where the class is spent — through `Limit.continuousOn_fieldCoeff_time` and
`Limit.RegIterZero.continuousOn_comp`, both of which need the time-Lipschitz field `hlip` in
addition to fibre continuity.

Given one uniform envelope bound, `hlip` is not an extra assumption: item 1 puts every `w s` in
`L^2` with a uniform norm bound, item 4 turns that into a uniform envelope on the vector field
along the curve, and `Limit.envBound_intervalIntegral_sub` reads the Duhamel increment as
`L |t - t'|` with the same constant `L`.

## Compatibility notes

- **GATE C(C-i)'s two slots alone do NOT produce `hlip`, and the reason is structural.** C-i's
  first slot gives continuity of the *fibre* `w t k` at each frozen `t`, not continuity of
  `s |-> w s k eta` in `s`; the latter does follow from the Duhamel identity and C-i's second slot,
  but only at a **frozen** `(k, eta)`, while `Limit.continuousOn_regQuad_time` needs the moving
  argument `s |-> w s (k - l) (eta - s.l)` — genuine joint continuity in `(s, eta)` — and
  `Limit.continuousOn_fieldCoeff_time` needs a modulus uniform in the velocity fibre. Neither is
  available from a pointwise-in-`(k, eta)` statement.
- **This does not make `hbarrier` self-sufficient.** The landed
  `Limit.exists_global_regProfileRhsZeroSolution_of_barrier` quantifies over a `w` with no envelope
  bound at all, and none is derivable: `Limit.envSup q0 (w .)` is a supremum of functions continuous
  in `t`, hence lower semicontinuous and possibly `+infinity`, and nothing in C-i's slots is uniform
  in `(k, eta)`. See `Limit/Existence/Barrier/Main.lean` and
  `DEC-P20-barrier-local-boundedness`.
- **`envBound_of_envBound_interior` was GENERALIZED IN PLACE on 2026-08-29** — blueprint §10 item
  20, GATE P20-F branch (F-i), decided, and disclosed here as well as in the theorem's own
  docstring and the landing commit. As originally landed it took a whole
  `Limit.RegIterZero q0 S L 0 sigma w` and spent **exactly one** of its three fields, `hlip`, at a
  single line; the class is now replaced by that one hypothesis
  (`forall t in Icc (-sigma) sigma, forall t' in Icc (-sigma) sigma, EnvBound q0 (L.|t - t'|) (w t - w t')`)
  and the unused implicit `{S}` disappears. The proof body is unchanged apart from the two
  `Limit.window_zero` rewrites the class spelling forced. The theorem is **strictly more general**:
  the graded barrier quantifies over an arbitrary `w` and can build no class at all, while its own
  graded modulus (`Limit.envBound_momentOf_sub_of_duhamel`) is exactly this hypothesis at a fixed
  multi-index. The one landed call site — `Limit.envBound_le_of_duhamel` in
  `Limit/Existence/Barrier/EnvGrowth.lean` — now passes `hclass.hlip` through the
  `Limit.window_zero` rewrite it previously performed internally; a repository-wide search found no
  other reference in either repo. **The generalization has, as it turns out, no graded consumer**:
  `Limit/Existence/Barrier/GradedGrowth.lean` never differentiates and so needs no open-to-closed
  transfer at all (see that module's page). The edit stands on the recorded ground that it
  strengthens a landed theorem and removes a class dependency, not on a downstream need.
- `MATH-P20-barrier-q0-threshold` **binds** this module: item 1's `d < q0` is a hypothesis of every
  statement here except `envBound_of_envBound_interior`.
- No `alignment:` rows: this is the step at which the source passes from the integral equation to
  the differential one, and it carries no label of its own. `source:` is set because the module
  exists to realize that step of `prop:P00-continuation` on this carrier.

## Downstream users

`Limit/Existence/Barrier/L2Growth.lean` (item 9), `Limit/Existence/Barrier/EnvGrowth.lean`
(item 10) and `Limit/Existence/Barrier/Main.lean` (item 11).

## Deferred tasks

- `DEC-P20-interior-transfer-generalize` — GATE P20-F branch (F-i): `envBound_of_envBound_interior`
  was generalized in place rather than twinned. Recorded, `trigger: manual`; see Compatibility
  notes for exactly what changed and what it cost.
- `DEC-P20-barrier-local-boundedness` — this module measures exactly what the landed `hbarrier`
  slot is missing, and shows that the missing piece is a single envelope hypothesis and nothing
  else.
- `MATH-P20-barrier-q0-threshold` — binds here.
