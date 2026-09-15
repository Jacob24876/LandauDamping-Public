---
module_path: LandauDamping/Limit/RegFieldModeSum.lean
import_path: LandauDamping.Limit.RegFieldModeSum
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: cor:P15-field-appl
    declaration: fieldCoeff_l1_le_xlowNorm
    status: partial
    divergence: "Clause (a) only -- `lem:P15-field` read at `u := J_eps f_eps(t)` -- and on the
      coefficient side. The source's clause (a) displays
      `||F_eps[f_eps](t)||_{W^{1,infty}_{z,v}} <= (1+T) C_{1,sigma+1} 2 C_J K_Ener eps_0`; the Lean
      conclusion is the mode-sum bound that display is derived from, at the `X_low` measure of the
      datum rather than at the `Ener` budget, so the `(1+T)` factor and the `C_J K_Ener eps_0`
      instantiation are the caller's to supply. Clause (b) -- the REGULARIZER difference
      `(J_eps - J_eps') f_eps'` at a fixed argument -- is NOT this module: it is blueprint item 14
      (`Limit.Jeps_sub_xlowLo_le`). `fieldCoeff_sub_l1_le_xlowNorm` here is a different statement,
      the DATUM difference at a fixed regularizer, which the source does not display separately."
  - label: eq:P15a-aniso-sup
    declaration: fieldCoeff_l1_le_xlowNorm
    status: partial
    source: p15a-cauchy-repair
    divergence: "The regularized reading of the landed bare twin
      `Limit.bareFieldCoeff_l1_le_xlowNorm`, and it inherits that row's two divergences verbatim:
      the signature adds `hq : d < 2 * Nat.floor P.m` (the landed idiom for `ass:P01-params`'s
      `m > d/2` at the integer order, NOT derivable from `LDParameters.hm` -- at `d = 1`, `m = 3/5`
      the real bound holds while `d < 2 * floor m` reads `1 < 0`), and the sup-norm half of
      `eq:P15a-aniso-sup` is not restated (it is `pullbackField_WNinf_le_uniform` at `N = 0`, which
      additionally needs `0 <= t` and a moment summability at EVERY order `m`, whereas `X_low`
      controls the single order `q_0`). What is new here and is NOT a weakening: the datum is
      `J^flat_eps a_0` rather than `a_0`, and the constant is the same `fieldSumConst` -- `eps`
      occurs in the statement only as the hypothesis `0 < eps`."
  - label: eq:P15a-aniso-Hq0
    declaration: fieldCoeff_l2_weighted_le_xlowNorm
    status: partial
    source: p15a-cauchy-repair
    divergence: "The regularized reading of the landed bare twin
      `Limit.bareFieldCoeff_l2_weighted_le_xlowNorm`, and it inherits that row's divergences
      verbatim. The source states this as a bound on `||F[h](t)||_{H^{q_0}_{z,v}}`, which is
      `+infinity` for every nonzero field because the free-transport pullback of a torus function is
      not square-integrable over `T^d x R^d` (register entry `MATH-P15a-aniso-Hq0`); the Lean
      statement is the source's own Step-4 intermediate bound, on the `l^2_k(<k>^{q_0})` field mode
      sum. Also inherited: the added `hq : d < 2 * Nat.floor P.m`, and the factor
      `sqrt(#{alpha : |alpha| <= floor m})` in `fieldL2Const`, the cost of the finite-`alpha`
      Cauchy-Schwarz used in place of a countable `l^2` Minkowski inequality neither repository
      has. As on the `l^1` row, the datum is `J^flat_eps a_0` and the constant is `eps`-free."
tags:
  - landau-damping
  - p15
  - field-bound
  - x-low
  - regularizer
---

# `LandauDamping/Limit/RegFieldModeSum.lean`

`cor:P15-field-appl`(a): the ε-uniform `ℓ¹_k` and `ℓ²_k(⟨k⟩^{q_0})` field mode sums for the
**regularized** field `Ê_ε[a₀]`, at the same constants as the bare ones, plus their difference
forms.

## Main theorems

- `norm_Jeps_le_of_forall_le` — a convolution against `Θ_ε` cannot exceed a uniform bound on its
  argument: `(∀ ξ, ‖â(k,ξ)‖ ≤ S) ⟹ ‖Ĵ^♭_ε a(k,η)‖ ≤ S`, every `η`. `Θ_ε ≥ 0` has unit mass and
  `Π_ε` is `{0,1}`-valued, so the regularizer is an average.
- `latticeBracket_rpow_mul_norm_Jeps_le` — **finding F1's whole content**: the same contraction
  against the *mixed*-bracket weight, `(∀ ξ, ⟨k,ξ⟩^P‖â(k,ξ)‖ ≤ S) ⟹ ⟨k⟩^P‖Ĵ^♭_ε a(k,η)‖ ≤ S`.
- `trace_bound_Jeps` — `lem:P15-field` Step 2 at the regularized trace, **with the bare constant
  and no `ε`**. The `htrace` slot of `bareFieldCoeff_mode_sum_le_of_trace` at `b := J^♭_ε a₀`.
- `fieldCoeff_l1_le_xlowNorm` — `cor:P15-field-appl`(a), `ℓ¹_k` form.
- `fieldCoeff_l2_weighted_le_xlowNorm` — `cor:P15-field-appl`(a), `ℓ²_k(⟨k⟩^{q_0})` form.
- `fieldCoeff_zero_sub` — the regularized field difference is the field of the difference,
  `FieldTrace.fieldCoeff_sub` packaged at the moment family's zero index.
- `fieldCoeff_sub_l1_le_xlowNorm`, `fieldCoeff_sub_l2_weighted_le_xlowNorm` — the same two bounds
  at a **difference** of two data, which is what makes the Grönwall coefficient of
  `prop:P15-cauchy` quadratic in `‖h‖_{X_low}` rather than `O(M)`.

## Mathematical role

`prop:P15-cauchy` compares two solutions at `ε ≠ ε'`, so **no constant in its proof may mention
either**. The landed field mode sums (`Limit/FieldModeSum.lean`,
`Limit/CauchyRepair/FieldXlow.lean`) are `ε`-free but are stated at the *bare* datum `a₀`, while
the profile equation drives the field through `J^♭_ε a₀`. This module closes that gap without
re-deriving a single estimate.

The mechanism is that `lem:P15-field` touches the datum in exactly one place — its Step 2, the
pointwise trace bound at the moving point `η = t·k` — and everything after that step is about `W`,
`k` and the right-hand moment sum only. Step 2 is therefore promoted to a hypothesis
(`bareFieldCoeff_mode_sum_le_of_trace` and the `_of_trace` forms in `FieldXlow.lean`), and the
regularized datum discharges *the same hypothesis with the same constant*: `fiber_sup_le_moment_sum`
is pointwise in the velocity frequency, so `⟨k⟩^P‖â₀(k,ξ)‖ ≤ C_sup·S(k)` holds at **every** `ξ`,
and an average against a nonnegative unit-mass kernel cannot exceed a uniform bound. The heat
average and the mode cutoff cost literally nothing.

## Downstream users

The `Lin` bound of `prop:P15-cauchy` (blueprint item 21) — clause (i), the `∇_v f⁰` term, is where
`fieldCoeff_sub_l1_le_xlowNorm` makes the estimate `O(‖h‖)` rather than `O(M)` — and the `Rem`
bound (item 22), whose first two summands are the field difference at a fixed datum.

## Compatibility notes

`hint` (fibre integrability of `ξ ↦ Θ_ε(η−ξ)·â₀(k,ξ)`) travels on every statement here, because
`Jeps` is a Bochner integral and a Bochner integral of a non-integrable function is `0` by
convention. In applications it is `FieldTrace.integrable_thetaepsHeat_mul_fiber`, Hölder
`L²·L² ⊆ L¹` against `Θ_ε ∈ L²`.

All four field bounds require the velocity-moment naming identity only on
`multiIndexLeDeg d (Nat.floor P.m)`, exactly the finite range that their trace sums consume. This
matches `RegProfileSolution.hvel` and is a hypothesis weakening from the former full-family
surface. The two difference bounds state that truncated hypothesis **at the difference family**
`a − a'`; subtraction preserves it by the same pointwise derivative identity as
`isVelocityMomentFamily_sub`. The remaining hypotheses come from `S3RegX_sub`,
`integrable_weight_norm_sq_sub`, and `weightedCoeffSq_sub_ne_top`. The four
measurability/`MixedCoeffL2` slots are needed at `a` and
`a'` separately, because splitting `J^♭_ε(a₀ − a'₀)` is a Bochner split.

## Deferred tasks

None. The `ε`-uniform regularized field mode sum was the one genuinely missing ingredient the
2026-08-21 pricing of `MATH-P15-cauchy-derivloss` named; it is closed here.
