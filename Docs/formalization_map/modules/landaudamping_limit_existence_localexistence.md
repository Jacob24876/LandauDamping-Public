---
module_path: LandauDamping/Limit/Existence/LocalExistence.lean
import_path: LandauDamping.Limit.Existence.LocalExistence
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P10-D-duhamel
    declaration: picardLimitZero_duhamel
    status: partial
    source: p10-density-volterra-reduction
    divergence: "The label's Duhamel identity, at the multi-index `alpha = 0` only and on the
      bounded two-sided window `[t0 - r, t0 + r]` about an arbitrary base time, for the field this
      module constructs. The label derives the identity FROM a `C^1` solution in `X_*`; here it is
      the fixed-point property of the Picard limit, and it is what the equation is then read off."
  - label: eq:reg-profile
    declaration: picardLimitZero_hasDerivAt
    status: partial
    divergence: "The equation is delivered at the multi-index `alpha = 0` only, and on a bounded
      two-sided window `(t0 - r, t0 + r)` rather than on `[0, infinity)`. At `alpha = 0` it is the
      source equation verbatim (the landed `Limit.regQuadMoment_zero` is unconditional, so
      `Limit.regProfileRhsZero` IS `heqn`'s right-hand side there); at `alpha != 0` nothing is
      claimed, because that needs `d_eta^alpha` to pass the Duhamel time integral."
  - label: prop:P00-local
    declaration: exists_regProfileRhsZeroSolution
    status: partial
    divergence: "Local existence at the multi-index `alpha = 0` only, on a two-sided window
      `(t0 - r, t0 + r)` about an arbitrary base time with an explicit `r` from
      `Limit.PicardSetup` rather than up to a maximal time, in the pointwise weighted envelope on
      the coefficient carrier rather than in `X_*`, and with **no uniqueness** in this declaration
      (the label asserts a unique maximal solution; the uniqueness half is
      `Limit.duhamel_unique_long`). The `C^1` regularity the label states is delivered as a
      pointwise `HasDerivAt` at every frequency, which is the landed solution concept's own
      formulation."
  - label: prop:P00-local
    declaration: exists_regProfileRhsZeroSolution_nondegenerate
    status: partial
    divergence: "Same scope as the row above, with two nondegeneracy conjuncts added that the label
      does not state: the constructed field is nonzero wherever the datum is, and is not supported
      on the zero mode whenever the datum has a nonzero mode."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - headline
---

# `LandauDamping/Limit/Existence/LocalExistence.lean`

P20 Layer F: **the fixed point, and local existence for `eq:reg-profile` at `alpha = 0`.**

This is the module that constructs a solution. Before it, nothing in this repository produced a
non-trivial solution of `eq:reg-profile`: the two landed witnesses
(`Limit.regProfileSolution_zero`, `Limit.regProfileSolution_of_zeroMode`) are the zero datum and the
stationary spatially homogeneous family, both of which generate **no field at all**
(`Limit.fieldCoeff_eq_zero_of_homogeneous`), so the equation degenerates to `d_t a = 0`.

## Main definitions

- `picardLimitZero` — the Picard limit from the base time `t0`, taken pointwise in `(k, eta)` at
  each time. Total in `t`; off the window `[t0 - r, t0 + r]` the value is Mathlib's junk limit, which
  is harmless because every statement carries `t` in range.

## Main theorems

- `picardIterZero_dist_succ_le` — the unweighted increment bound the geometric Cauchy criterion
  consumes.
- `picardIterZero_cauchySeq` — the iterates are Cauchy **at every frequency**.
- `tendsto_picardIterZero` — the convergence statement.
- `envBound_picardIterZero_sub_limit` — the geometric tail bound in the **envelope**: the weighted
  sequence obeys the same geometric increment bound, so the same tail estimate applies. This is the
  quantitative form of "the convergence is uniform in `(k, eta)`".
- `continuous_of_uniform_geometric` — a uniform limit of continuous functions is continuous, in the
  shape the limit presents.
- `regIterZero_picardLimitZero` — the limit inherits the class. `henv` and `hlip` pass as
  inequalities; `hfib` passes because the convergence is *uniform* in the velocity frequency, which
  is exactly what the envelope provides and what an `xlowNorm` contraction would not give.
- `picardLimitZero_base_time` — the limit at the BASE TIME is the datum. Replaces the landed
  `picardLimitZero_zero_time`, which is this at `t0 = 0`.
- `picardLimitZero_duhamel` — **the limit solves the Duhamel equation.** Both sides of
  `a^{(n+1)} = f^in_0 + int_{t0}^t R_eps(s, a^{(n)}(s))` converge, the right one because the
  Lipschitz estimate turns the envelope tail bound into a bound on the integral's increment. No
  dominated convergence is needed. The landed hypothesis `|t| <= T` became membership of the window,
  which is a simplification: the landed proof used the absolute bound only to re-derive it.
- `picardLimitZero_hasDerivAt` — **the constructed field solves `eq:reg-profile` at `alpha = 0`**,
  as a two-sided `HasDerivAt`, at every `t` in the open window `(t0 - r, t0 + r)` — in particular at
  the base time `t0`, which is why the whole construction runs two-sidedly.
- `exists_regProfileRhsZeroSolution` — **the local existence headline**: a field on the window
  `[t0 - r, t0 + r]` that equals the datum at `t0`, stays in the envelope ball, has continuous
  velocity fibres, and solves the equation at `alpha = 0` on `(t0 - r, t0 + r)`.
- `exists_regProfileRhsZeroSolution_nondegenerate` — the same with the two nondegeneracy conjuncts
  `run_acceleration.md` section 7 requires: the constructed field is nonzero wherever the datum is,
  and is not supported on the zero mode whenever the datum has a nonzero mode. Those are exactly the
  two degeneracies the landed witnesses exhibit.

## Mathematical role

The existence half of the endgame's "hole". What remains for a full `Limit.RegProfileSolution` is
`heqn` at `alpha != 0` (blueprint item 35's `d_t`/`d_eta^alpha` interchange) and nothing else; see
`Limit/Existence/SolutionOn.lean` for the field-by-field account.

## Downstream users

`Limit/Existence/SolutionOn.lean`. A follow-on packet: the moment hierarchy, the Gevrey upgrade, and
the continuation argument.

## Compatibility notes

- The equation holds on the **open** window `(t0 - r, t0 + r)`. At `t0 = 0` that contains `[0, r)`,
  which is the interval `Limit.RegProfileSolutionOn` uses; at `t0 != 0` a caller wanting the bridge
  must supply `Set.Ico 0 T' ⊆ Set.Ioo (t0 - r) (t0 + r)` itself.
- Uniqueness is not claimed here. The Grönwall route to it (`Limit.sqXlow_le_gronwallBound`) is
  stated in `xlowNorm`, and no comparison between the envelope and `xlowNorm` exists on this
  carrier; the contraction supplies uniqueness directly in `Limit/Existence/Uniqueness.lean`.
- **P20a Part A base-time generalization, disclosed** (GATE P20a-B branch (B-i)). Every declaration
  here moved from base time `0` on `[-T, T]` to an arbitrary base time `t0` on `[t0 - r, t0 + r]`;
  `picardLimitZero` gained a `t0` argument and `picardLimitZero_zero_time` was renamed
  `picardLimitZero_base_time`. Landed statements are recovered at `(t0, r, T) := (0, T, T)`, so no
  fidelity verdict changes — the `alignment:` rows above are the landed sentences with the interval
  rewritten.

## Deferred tasks

`DEC-P20-moment-construction` (`heqn` at `alpha != 0`), `MATH-P20-apriori-barrier` (the global
headline), `MATH-P20-envelope-not-xlow`.
