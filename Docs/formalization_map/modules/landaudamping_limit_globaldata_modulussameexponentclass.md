---
module_path: LandauDamping/Limit/GlobalData/ModulusSameExponentClass.lean
import_path: LandauDamping.Limit.GlobalData.ModulusSameExponentClass
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - gevrey
  - envelope
  - sobolev
  - same-exponent
---

# `LandauDamping/Limit/GlobalData/ModulusSameExponentClass.lean`

The same-exponent envelope trade of `Limit/GlobalData/ModulusSameExponent.lean`, restated with the
constant bound **before** the coefficient field rather than after it. Written for the final stage of
`MATH-MAIN-same-exponent` (`_formalization/r2_hingev_migration.blueprint.md`, Stage 4).

## Main theorems

- `exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class` — for every `μ < λ₀` and every
  real `G` there is one `K ≥ 0` such that **every** `c` with `GevBound λ₀ P.s G c` obeys
  `Ψ_{r,μ,P.s}(k,η)·‖c(k,η)‖ ≤ K·e^{−((λ₀−μ)/4)⟨k,η⟩^{P.s}}`.
- `exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class` — its squared form, at the
  margin `(λ₀−μ)/2`.

## Mathematical role

Three consumers need the constant chosen before the field, and none of them can use
`Limit.exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le`, whose `K` is produced from a
particular `c`:

- `Limit/GlobalData/Integrability.lean` — a dominated-convergence majorant must dominate the
  integrand at *every* time of a window at once, and `t ↦ S.a t α` is a different field at each
  time;
- `Limit/GlobalData/EnergyDeriv.lean` — Mathlib's
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` wants one bound outside the time quantifier,
  which is exactly what `Limit.exists_bound_gevEnergyDeriv` states;
- `Limit/GlobalData/ModulusSolution.lean` — the same, for the increment `S.a t α − S.a t₀ α` along
  a test sequence.

The reordering is legitimate here and was not legitimate for the single-field form only because
`Limit.gevSameExponentConst` is explicit: it is `max(G,0)·(p/(sδ))^{p/s}e^{−p/s}` at `p = max r 0`
and `δ = (λ₀−μ)/2`, so it depends on `P`, `r`, `μ`, `λ₀` and `G` and on nothing about `c`. That
constant, and the pointwise estimate at it
(`Limit.sobolevGevreyWeight_mul_norm_le_sameExponent`), were factored out of
`Limit/GlobalData/ModulusSameExponent.lean` in the same change; the existential form there is now a
three-line corollary of them.

This module **replaces** `Limit.exists_sobolevGevreyWeight_gevBound_exp_le_order` and
`Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order` (`Limit/GlobalData/Envelope.lean`) at
every consumer on the datum path. Those have the same class-uniform shape but buy it with the
exponent gap `P.s < P.sstar`, and are **false once the exponents agree**
(`MATH-MAIN-same-exponent` carries the counterexample). The price of the replacement is the
radius-gap hypothesis `μ < λ₀` in place of the pinned form's `0 ≤ μ`.

## Compatibility notes

- **The radius gap is free on the datum path, and no `LDParameters` field changed.** The solution
  carrier of `Limit/Existence/Gevrey/` has an envelope at *every* radius below `P.lam1`
  (`Limit.gevBound_momentOf_picardLimitZero` and its global twins), while every weight radius the
  construction asks for is `lam P t ≤ lam P 0 < P.lam1` (`LandauDamping.lam_lt_lam1`).
  `Limit.gevWindowRadius P = (lam P 0 + P.lam1)/2` is the radius the window envelope is delivered
  at, and `lam P 0 < gevWindowRadius P` is the gap.
- **The two margins mirror the pinned lemmas slot for slot** — `(λ₀−μ)/4` linear, `(λ₀−μ)/2`
  squared, against the pinned `λ'/4` and `λ'/2` — so the consumers' arithmetic transcribes with
  `λ'` replaced by the gap `λ₀ − μ`. The linear form's own proof has `(λ₀−μ)/2` available and
  throws half of it away; nothing downstream wants the sharper constant.
- **`max G 0` rather than `G`** in the constant, only so that it is manifestly nonnegative without
  an inhabitant of the class to read `Limit.GevBound.nonneg` off. On a nonempty class the two
  agree.
- **`LDParameters.hs` is used nowhere** in this file.

## Downstream users

- `LandauDamping/Limit/GlobalData/Integrability.lean` —
  `continuousOn_weightedCoeffSq_toReal_of_solution`'s majorant.
- `LandauDamping/Limit/GlobalData/EnergyDeriv.lean` — `exists_bound_gevEnergyDeriv` and
  `weightedCoeffSq_toReal_hasDerivAt_of_gevBound`.
- `LandauDamping/Limit/GlobalData/ModulusSolution.lean` — `enerModulus_of_solution`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** These are class-uniform same-exponent forms of
  `Limit/GlobalData/Envelope.lean`'s own helpers, which carry no source label either; the labelled
  statements they serve carry their rows on the pages of the modules that state them.
