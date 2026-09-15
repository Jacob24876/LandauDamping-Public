---
module_path: LandauDamping/Limit/Existence/MomentRhs.lean
import_path: LandauDamping.Limit.Existence.MomentRhs
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:P07-leibniz
    declaration: envBound_gradVCoeff
    source: p07-energy-linear-background
    status: proved
    divergence: "The **envelope reading** of the label's two-term Leibniz identity
      `d^alpha(xi_j fhat) = xi_j d^alpha fhat + alpha_j d^{alpha - e_j} fhat`, at every multi-index:
      the identity itself is `Limit.gradVCoeff`'s definition, and what is proved here is that the
      two terms are envelope-bounded at order `q0` by `(1 + |alpha|) . S_{f0}(|alpha|)` when the
      equilibrium is bounded at `q0 + 1`. The extra order is spent on the degree-one factor
      `|eta_j| <= ||eta|| <= <k,eta>`, which is where the equilibrium's one-order-higher convention
      comes from."
  - label: eq:reg-profile
    declaration: envBound_regQuadMoment
    status: proved
    divergence: "The quadratic term of the label at every velocity moment, in the pointwise
      envelope on the coefficient carrier rather than in `X_*`. A four-step composition of landed
      general-`alpha` lemmas; no new estimate."
  - label: eq:reg-profile
    declaration: envBound_regProfileRhs
    status: proved
    divergence: "The whole right-hand side of the label at every velocity moment, term for term, in
      the pointwise envelope on the coefficient carrier rather than in `X_*`, and pointwise in one
      time `t` under the ABSOLUTE hypothesis `|t| <= T`. No base time enters."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - envelope
  - moment-hierarchy
---

# `LandauDamping/Limit/Existence/MomentRhs.lean`

P20b **Layer I2** — the per-order closure table for `eq:reg-profile`'s vector field. Blueprint items
6–10. The landed `Limit/Existence/Rhs.lean` closes the envelope at the multi-index `alpha = 0`; this
module closes it at **every** `alpha`, which is what the graded Picard iteration of Layers I5–I7
iterates.

## Main definitions

- `regQuadMomentEnv` — the quadratic term's per-order envelope constant (blueprint item 7): the
  outer Leibniz sum of the shear constant times `C_W . S_0` times the inner `D_t S_eps` constant.
  The one-step-lower parameter `R` stays a parameter, for the heartbeat reason
  `Limit.dtSepsMomentEnv`'s docstring records.
- `rhsMomentEnvConst` — the whole right-hand side's per-order constant (item 9): background plus
  quadratic. Its `Sf0` slot is **order-indexed** (`ℕ → ℝ`), matching item 6 and blueprint §2's
  convention, while `S` and `R` stay multi-index-indexed because `Limit.sepsMomentEnv` does.

## Main theorems

- `envBound_gradVCoeff` — **item 6**, `eq:P07-leibniz` in the envelope at every multi-index.
- `envBound_dtSymbol_mul_sepsMoment` — the streaming half of the landed
  `Limit.envBound_dtMoment_sepsMoment`'s proof, extracted so that the `beta j = 0` branch can use
  it on its own.
- `envBound_dtMoment_sepsMoment_lower` — **the one sharpening this layer needed, and the whole
  content of the triangularity.** The landed lemma's `hR` asks `R` to dominate
  `sepsMomentEnv d (beta - e_i) S` at **every** `i`; because `beta - Pi.single i 1` is truncated
  `ℕ` subtraction, at an `i` with `beta i = 0` that index is `beta` itself, so the hypothesis
  demands `R` dominate the budget at the *same* total order. Feeding that into Layer I3 would put an
  order-dependent factor on the **top**-order coefficient and "one horizon serves every order" would
  be false. The remainder carries the factor `beta j`, which vanishes exactly when the index fails
  to descend, so `R` is only ever read where the total order is genuinely `|beta| - 1`.
- `dtSepsMomentEnv_nonneg`, `regQuadMomentEnv_nonneg`, `rhsMomentEnvConst_nonneg`, `sepsMomentEnv_add` — the arithmetic of the constants.
- `envBound_regQuadMoment` — **item 8**, the quadratic term at every order.
- `envBound_regProfileRhs` — **item 10**, the whole vector field at every order. This *is* `heqn`'s
  right-hand side at index `alpha`.

## Mathematical role

The closure table the graded iteration needs, one row per multi-index. Nothing here is a new
estimate: every bound is a composition of landed general-`alpha` lemmas (blueprint §0.2/§0.9), which
is why this is the cheapest layer of Part A.

## Downstream users

`Limit/Existence/MomentRhsLip.lean` (the difference form), `Limit/Existence/Budget.lean` (the
collapse to the total order), and through them the graded Picard iteration.

## Compatibility notes

- Every estimate is pointwise in one time under the **absolute** hypothesis `|t| <= T`; no base time
  enters this layer under either branch of GATE P20b-E. Consumers reach `|t| <= T` from window
  membership through `Limit.abs_le_of_mem_window` / `PicardSetup.abs_le_of_mem` at the call site.
- Item 9's optional monotonicity-in-`T` lemma is **not** provided here: the landed
  `Limit.exists_picardSetup` no longer coarsens from `T = 1`, so the base-point-uniform item 25 does
  not spend it. The base-`0` corollary does, and `Limit.rhsMomentTop_le_of_le` supplies exactly the
  one instance needed, in `Budget.lean`.

## Deferred tasks

`DEC-P20-moment-construction` stays open until Part A's Layer I7 lands `heqn` at every truncated
`alpha`.
