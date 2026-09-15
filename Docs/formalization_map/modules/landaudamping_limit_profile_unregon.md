---
module_path: LandauDamping/Limit/Profile/UnregOn.lean
import_path: LandauDamping.Limit.Profile.UnregOn
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:unreg-profile
    declaration: UnregProfileSolutionOn
    status: partial
    divergence: "A horizon- and moment-range-restricted form of the landed solution concept
      `Limit.UnregProfileSolution` -- `hvel` and `hmeas` on `Set.Icc 0 T`, `heqn` on the OPEN
      `Set.Ioo 0 T`, and all three at `|alpha| <= floor P.m` instead of at every time and every
      multi-index -- introduced as a separate structure so that no landed statement is edited."
  - label: eq:unreg-profile
    declaration: unregOn_diff_hasDerivAt
    status: partial
    divergence: "`Limit.unreg_diff_hasDerivAt` restricted to `t` in `Set.Ioo 0 T` and to
      `|alpha| <= floor P.m`, which is the domain on which the horizon-indexed concept asserts its
      equation; otherwise identical, including that landed statement's pointwise-in-`(k, eta)`
      divergence."
tags:
  - solution-concept
  - epsilon-limit
  - velocity-moments
  - horizon
---

# `eq:unreg-profile` on a horizon, at the retained moments

## Main definitions

- `UnregProfileSolutionOn` — the horizon-indexed sibling of
  `Limit.UnregProfileSolution`: `hvel` and `hmeas` on `Set.Icc 0 T`, `heqn` on the **open**
  `Set.Ioo 0 T`, all three at `|α| ≤ ⌊P.m⌋`.
- `UnregProfileSolution.restrictOn`, `FiniteMomentUnregProfileSolution.restrictOn` — the two
  restriction maps, both global → local.

## Main theorems

- `nonempty_unregProfileSolutionOn` — the structure is inhabited at every horizon.
- `unregProfileSolutionOn_of_zeroMode` — and inhabited at an *arbitrary* zero-mode-supported
  velocity-moment family, so it does not force `a ≡ 0`.
- `unregOn_diff_hasDerivAt` — the three-term bilinear difference equation, at an interior
  horizon time and a retained multi-index.

## Mathematical role

`MATH-R9-limit-class-membership` item (b2). The landed `Limit.UnregProfileSolution` asserts its
naming identities at **every** real time and **every** multi-index, and its equation at every
`0 ≤ t` and every multi-index. The `ε` limit supplies neither shape: the naming identity holds on
`Set.Icc 0 T` and on `multiIndexLeDeg d ⌊P.m⌋`
(`EpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep`), the equation on the **open**
`Set.Ioo 0 T` and on the same range (`EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on`;
the two endpoints are `MATH-P15E-pointwise-equation-endpoints`). So the mismatch is in *two*
variables, and only the moment index had ever been addressed
(`Limit.FiniteMomentUnregProfileSolution`).

The structure is **new**, not an edit — exactly `GATE P20-A` branch (A-i)'s reason for
`Limit.RegProfileSolutionOn`, which this module mirrors field for field. Nothing landed changes;
the restriction maps are the only relation between the concepts and both go global → local.

`Limit.EpsilonLimitEquationSetup.unregProfileSolutionOn_limit`
(`HkmClass/SolutionOnLimit.lean`) is what the structure was for: it **inhabits** this concept at
the `ε`-limit family, which no unregularized solution concept in this repository could be before.

## Interval and regime

`hvel` and `hmeas` on `[0, T]`, `heqn` on `(0, T)`, all at `|α| ≤ ⌊P.m⌋`; `a` and `f0` total, as in
the global concept. Every `d`, every kernel symbol `W`, every `T`. Nothing here is an inequality.

## Downstream users

- `LandauDamping/Limit/EpsilonLimit/HkmClass/SolutionOnLimit.lean` — the inhabitation at the
  `ε` limit.

## Compatibility notes

- `hmeas` is truncated in **both** variables, unlike `FiniteMomentUnregProfileSolution.hmeas`,
  and the reason is specific rather than cosmetic: the limiting family is a `Filter.limUnder`
  whose convergence is proved only inside those binders, so outside them it is Mathlib's junk
  value — and a junk value is not a measurable function of `(k, η)`.
- `unregOn_diff_hasDerivAt` does **not** repeat the algebra of `Limit.unreg_diff_hasDerivAt`.
  That proof was refactored in the same pass through `Limit.unreg_diff_hasDerivAt_of_heqn`
  (`Limit/Profile/Unreg.lean`), which takes the two pointwise equations as hypotheses and so does
  not see the restricted binders at all. The landed statement is unchanged; only its proof moved.

## Deferred tasks

- `MATH-R9-limit-class-membership` — there is deliberately **no** `UnregClassOn` and no
  `unreg_uniquenessOn` here. `Limit.UnregClass`'s fields are statements about `U.a` and `U.f0`
  alone (it never projects `hvel` or `heqn`), so re-indexing it onto this structure is a signature
  change with no mathematical content; but note that the class *does* assert `hbconj`, `hareg`,
  `hS3`, `hS3mid`, `hL2`, `hfin` at every real `t`, while the `ε` limit has all six only on
  `[0, T]`, so the horizon mismatch removed here from the *solution* concept is still present in
  the *class*. It is not on the critical path: the uniqueness theorem an `UnregClassOn` would feed
  carries `Limit.UnregDiffLicense` and `henergy` as hypotheses, which are pair-level and
  unavailable at the `ε` limit (item (b3), `MATH-P15a-uniqueness-assembly` residuals (a) and (b)).
- `MATH-P15E-pointwise-equation-endpoints` — `heqn`'s open interval is exactly that entry's gap,
  made visible in the structure rather than hidden in a hypothesis;
  `Limit.unreg_cauchy_stability`'s `henergy` slot quantifies over the closed `[0, T]`.
