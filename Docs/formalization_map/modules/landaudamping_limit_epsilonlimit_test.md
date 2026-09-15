---
module_path: LandauDamping/Limit/EpsilonLimit/Test.lean
import_path: LandauDamping.Limit.EpsilonLimit.Test
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
tags:
  - epsilon-limit
  - schwartz
  - pairing
---

# Finite-mode Schwartz tests on the coefficient carrier

## Main definitions

- `CoeffSchwartzTest` — a finite lattice mode set together with a Schwartz velocity-frequency fibre on each mode, vanishing off the mode set.
- `CoeffSchwartzTest.toCoeff` — the coefficient field obtained by evaluating the Schwartz fibres.
- `CoeffSchwartzTest.single` — the one-mode test; the witness that the class is not vacuous.
- `CoeffSchwartzTest.etaMul`, `CoeffSchwartzTest.shift` — the two test-side operations (coordinate multiplication, velocity-frequency translation) adjoint to the streaming multiplier and the shear change of variables.
- `coeffTestPairing` — the tested coefficient pairing `⟪ψ, g⟫ = ∑_k ∫_η conj(ψ_k)·g_k`.
- `EpsilonLimitSetup.commonF0` — the equilibrium datum shared by every regularization scale.

## Main theorems

- `CoeffSchwartzTest.toCoeff_apply`, `CoeffSchwartzTest.toCoeff_eq_zero_of_not_mem`, `CoeffSchwartzTest.toCoeff_apply_eq_zero_of_not_mem`, `CoeffSchwartzTest.single_toCoeff_apply` — evaluation and support of the underlying coefficient field.
- `memLp_two_polyMul_schwartz` — a polynomially bounded multiplier times a Schwartz function is square-integrable; the single analytic input of the two membership theorems below, needing no smoothness or temperate growth of the multiplier.
- `CoeffSchwartzTest.aestronglyMeasurable`, `CoeffSchwartzTest.lintegral_fibre_lt_top`, `CoeffSchwartzTest.weightedCoeffSq_ne_top` — measurability, per-fibre finiteness, and finite weighted mass at **every** real Sobolev order.
- `CoeffSchwartzTest.memLp_two`, `CoeffSchwartzTest.weighted_memLp_two` — the test and every Sobolev reweighting of it are honest `L²(coeffMeasure d d)` classes.
- `hasTemperateGrowth_coordC`, `hasTemperateGrowth_addRight`, `exists_norm_le_addRight` — the Schwartz-calculus licences for the two test-side operations.
- `CoeffSchwartzTest.etaMul_modes`, `CoeffSchwartzTest.etaMul_toCoeff_apply`, `CoeffSchwartzTest.shift_modes`, `CoeffSchwartzTest.shift_toCoeff_apply` — support and evaluation of those operations.
- `coeffTestPairing_apply` — the defining `tsum` collapses to a `Finset.sum` over the mode set, with no summability hypothesis on the second slot.
- `norm_toLp_eq_sobolevNormQ_zero`, `norm_coeffTestPairing_le` — Cauchy–Schwarz for the tested pairing, with measurability and finiteness licences required only of the second slot.
- `coeffPairing_sobolevMulCoeff_neg` — the hypothesis-free pointwise identity that moves the Sobolev weight from the field onto the test.
- `coeffTestPairing_tendsto_of_tendsto_Lp` — convergence of the stored Sobolev-multiplied `Lp` classes implies convergence of the raw tested pairings; the whole argument runs inside the `Lp` inner product, so no representative is ever evaluated pointwise.
- `coeFn_regXlowPoint_apply` — the stored carrier coordinate at a positive scale is the `L²` class of the Sobolev-multiplied raw moment.
- `EpsilonLimitSetup.regMoment_test_tendsto` — along `positiveScaleSeq`, every retained regularized moment converges to the canonical limit moment in the tested pairing, at every fixed horizon time.
- `EpsilonLimitSetup.commonF0_eq` — every scale's equilibrium datum is `commonF0`.

## Mathematical role

Stage A of the P15 Layer E nonlinear-graph identification. The `ε → 0` limit equation is to be
stated in a *tested* Duhamel form; this module builds the test class in which that statement is
made, and proves the two facts every later stage consumes — that a finite-mode Schwartz test
survives arbitrary real Sobolev reweighting inside `L²`, and that the tested pairing is
continuous for exactly the convergence the landed carrier provides.

Representative discipline is enforced structurally: no declaration here evaluates an `Lp` class
at a point `(k, η)`. Endpoint convergence goes through `toLp` and the canonical `xlowCoeffRep`
almost-everywhere bridge only.

## Downstream users

Stages B–E of `_formalization/p15e_nonlinear_graph.blueprint.md`: the test-side regularizer
convergence, the tested shear continuity, the tested right-hand side, and the identified
equation.

## Compatibility notes

`EpsilonLimitSetup.commonF0_eq` is stated **without** the blueprint's `0 < eps` hypothesis:
`EpsilonLimitSetup.hf0` is unconditional, so requiring positivity would only weaken the lemma.
Callers holding `heps` simply do not pass it.

## Deferred tasks

No `alignment:` row and no `source:` key: every declaration in this module is an exact helper
with no source label of its own.

**This module is not consumed by the route that landed.** The original blueprint's tested/weak-pairing
Stages A–B were superseded by `_formalization/p15e_nonlinear_graph_pointwise_replan.md`, which
reaches `eq:unreg-profile` pointwise instead, with no test-function layer; the row therefore landed
on `EpsilonLimit/PointwiseEquation.lean` and not here. Nothing in this module is wrong — every
declaration is a true, faithful helper — it is architecturally unnecessary once the pointwise route
is chosen, and the replan's "Disposition of `Test.lean`" section records the decision to leave it in
the tree rather than delete landed, audited Lean without a separate decision. The register entry
`MATH-P15E-nonlinear-graph-identification` was narrowed at Stage E′ to the residue `alpha != 0`.
