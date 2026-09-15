---
module_path: LandauDamping/Limit/GlobalData/VoltSplit.lean
import_path: LandauDamping.Limit.GlobalData.VoltSplit
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p13-density-bootstrap-improvement
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - integrability
  - measurability
---

# `LandauDamping/Limit/GlobalData/VoltSplit.lean`

P23 **Layer I**, item I2 part 1: the five analytic slots of `Density.Hnl_eq_THL_add_Tnl`,
discharged at the **regularized** density.

## Main theorems

- `nlSummand_eq_zero_of_not_mem_regModes` — off `Limit.regModes` the `l`-summand vanishes.
- `tsum_nlSummand_mul_eq_finsetSum` — the punctured lattice `tsum` is a `Finset.sum` at `0 < eps`,
  for any coefficient family.
- `summable_norm_nlSummand` — the `hsum` slot of `Density.Hnl_eq_THL_add_Tnl`, with no hypothesis
  on the potential, the datum or the time.
- `norm_nlSummand_le_envBound` — one `l`-summand, bounded by `d * C_W * S^2 * ||xi - tau*k||`.
- `norm_flatSymbol_mul_tsum_nlSummand_le` — the flat regularizer times the whole `l`-sum, bounded
  by `Limit.volterraNlBound` uniformly in `xi` and `k`, for ANY contraction.
- `continuous_nlSummand_of_envBound` — the `l`-summand is jointly continuous in `(tau, xi)`.
- `measurableSet_HLregion_prod`, `measurable_indHL_prod`, `measurable_indNotHL_prod` — the region
  indicators are measurable in `(tau, xi)`.
- `measurable_flatNlSum` — the `Theta`-free part of the flat integrand, jointly measurable.
- `split_integrability_of_solution` — the four integrability slots (`hxiHL`/`hxiNL` at every `tau`
  in the window, `htauHL`/`htauNL` on it), at any measurable contraction.

## Mathematical role

`Density.Hnl_eq_THL_add_Tnl` splits `H^{nl}` into `T_HL + T_nl` from five named hypotheses, and
its own module docstring says why they are hypotheses there: *"nothing in the landed tree currently
produces the dominating function `S(tau,xi)`."* At the **regularized** density that dominating
function is free. Three mechanisms, in the order they are spent:

1. **Finite support.** `Density.nlSummand`'s field factor is `CylinderFourier.fieldSymbol W (rho
   tau) l`, which at the density trace of a coefficient family is `FieldTrace.fieldCoeff eps W (b
   tau) tau l` (item I1), and that vanishes off `Limit.regModes`. So the `tsum` over `l != 0` is a
   `Finset.sum` — which is the `hsum` slot, and which makes every later step a finite sum. This is
   P23 item G4's observation (`MATH-P23-assP08R-free-at-regularized-density`) applied to the
   reaction summand rather than to the weighted density.
2. **The Gaussian gain.** The flat decomposition's outer regularizer is
   `r(k,xi) = Pi_eps(k) * sigma_eps(k,xi)`, and `sigma_eps(k,xi)` pays for the one power of `xi`
   that the streaming symbol `i(xi - tau k)` costs (`Limit.sepsSymbol_mul_norm_shift_le`). So the
   product is bounded by `Limit.volterraNlBound` uniformly in `xi` and `k` — the same constant
   `Limit.norm_regQuad_le_envBound` produces, for the same reason.
3. **Measurability, not continuity.** `Density.indHL` is the indicator of an OPEN set in
   `(tau, xi)` (`Density.HLregion` is a strict inequality between two continuous functions), hence
   measurable but not continuous.

**One theorem serves both regions.** `hxiHL`/`htauHL` and `hxiNL`/`htauNL` differ only in which
indicator multiplies the summand, and both indicators are contractions, so
`split_integrability_of_solution` is stated at an abstract coefficient family with
`||c tau xi l|| <= 1` and joint measurability. Nothing about the `HL` geometry is used beyond
`Density.norm_indHL_le_one` and the openness of the region.

## Downstream users

`LandauDamping/Limit/GlobalData/VoltEqn.lean` (item I2, step 3), which instantiates
`split_integrability_of_solution` twice.

## Compatibility notes

Mechanism 3 is why `Limit.integrable_thetaepsHeat_shift_mul` and
`Limit.integrable_prod_thetaepsHeat_mul` (`Limit/Profile/VolterraIntegrability/Clauses.lean`) now
take **`Measurable`** hypotheses where P22 item E3 landed them with `Continuous`. The weakening is
a strict generalization, is recorded on both declarations' docstrings and in
`DEC-P23-gaussian-engines-measurable`, and is what lets the indicator halves reuse the landed
engines instead of duplicating them.

## Deferred tasks

None.
