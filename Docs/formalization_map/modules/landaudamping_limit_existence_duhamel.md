---
module_path: LandauDamping/Limit/Existence/Duhamel.lean
import_path: LandauDamping.Limit.Existence.Duhamel
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:reg-profile
    declaration: regProfileRhs
    status: proved
  - label: eq:P10-D-duhamel
    declaration: duhamelMap
    status: partial
    source: p10-density-volterra-reduction
    divergence: "Names the MAP whose fixed point satisfies the label's identity, rather than the
      identity itself. The label states that a solution of `eq:P10-eqn` satisfies the Duhamel
      formula at fixed velocity frequency; the identity for the constructed field is
      `Limit.picardLimitZero_duhamel`, at `alpha = 0`."
  - label: eq:reg-profile
    declaration: regProfileRhsZero
    status: partial
    divergence: "The `alpha = 0` component of the equation's right-hand side only, as a closed
      expression in the single field `b_0`. Legitimate at that index because
      `Limit.regQuadMoment_zero` is unconditional and neither `regQuad` nor `regBg` sees the family
      beyond its zeroth moment; `Limit.regProfileRhs_zero_eq` is that identification."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - duhamel
---

# `LandauDamping/Limit/Existence/Duhamel.lean`

P20 Layer D: **`eq:reg-profile`'s vector field, its Duhamel map, and the Picard iterates.** Three
definitions and their unfoldings; nothing here is an estimate.

## Why `duhamelMap` is a new object

`Limit.profile_duhamel` extracts the Duhamel formula **from** a solution: it says that a
`RegProfileSolution` satisfies the integral equation. `duhamelMap` is the map whose fixed point
**is** a solution — the direction the existence theory needs and the one nothing in this repository
had. `run_acceleration.md` section 4.4(vi) records the gap; this closes the definitional half of it.

## Main definitions

- `regProfileRhs` — the right-hand side of `eq:reg-profile`, named, at every multi-index. It *is*
  `Limit.RegProfileSolution.heqn`'s derivative slot, term for term.
- `regProfileRhsZero` — its `alpha = 0` component, as a closed expression in one field.
- `duhamelMap` — `(Phi a)(t)_alpha = f^in_alpha + int_{t0}^t R_eps(s, a(s))_alpha`, from the base
  time `t0`, pointwise in `(k, eta)`.
- `duhamelMapZero` — the same at `alpha = 0`, on the single field.
- `picardIter`, `picardIterZero` — the iterates, seeded at the constant-in-time datum.

## Main theorems

- `regProfileRhs_apply`, `regProfileRhsZero_apply`, `duhamelMap_apply`, `duhamelMapZero_apply` — the
  unfoldings.
- `regProfileRhs_zero_eq` — the two spellings agree at `alpha = 0`, by the landed unconditional
  `Limit.regQuadMoment_zero`.
- `duhamelMap_base_time`, `duhamelMapZero_base_time` — the map at the BASE TIME returns the datum.
  This is the pinning `GlobalData13.hinit` asks of a constructed solution, at `t0 = 0`. They replace
  the landed `duhamelMap_zero_time` / `duhamelMapZero_zero_time`.
- `picardIter_zero`, `picardIter_succ`, `picardIterZero_zero`, `picardIterZero_succ` — the recursion
  equations.

## Mathematical role

The definitional layer between the closure estimates and the contraction. The `alpha = 0`
specialisations exist because blueprint section 0.4's measurement — that the `alpha = 0` equation is
*closed* — is what makes GATE **P20-B** branch (B-beta) possible.

## Downstream users

`Limit/Existence/Class.lean` onwards; `Limit/Existence/SolutionOn.lean` uses
`regProfileRhs_zero_eq` to read the `alpha = 0` construction in the landed syntactic shape.

## Compatibility notes

- `duhamelMap`'s integral is an `intervalIntegral`, so it takes Mathlib's junk value `0` at a
  frequency where the integrand is not interval-integrable.
  `Limit.intervalIntegrable_regProfileRhsZero` is what makes it the intended object.
- **P20a Part A base-time generalization, disclosed** (GATE P20a-B branch (B-i)). `duhamelMap`,
  `duhamelMapZero`, `picardIter` and `picardIterZero` each gained a base-time argument `t0`, inserted
  immediately before the datum, and integrate over `t0..t`; the two pinning lemmas are renamed
  accordingly. Every landed statement is the present one at `t0 := 0`, so no fidelity verdict
  changes. `regProfileRhs` and `regProfileRhsZero` deliberately take **no** base time: they are the
  vector field evaluated pointwise at one time (P20a blueprint section 0.2's first correction to
  `MATH-P20-basetime-picard`'s own file list).

## Deferred tasks

None of its own.
