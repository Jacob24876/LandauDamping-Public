---
module_path: LandauDamping/Limit/EpsilonLimit/PhysicalPDE/Directional.lean
import_path: LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Directional
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - fourier-inversion
  - epsilon-limit
  - regularity
---

# Reading the joint derivative off as a reconstruction

## Main definitions

- `dirSymbol` — the symbol `i(k·w + ⟪η,u⟫)` of the directional derivative `w·∇_z + u·∇_v` on the coefficient carrier.
- `dirMul` — the coefficient field multiplied by that symbol.

## Main theorems

- `dirMul_apply`, `inner_euclideanSingle`, `mixedIntRealDot_euclideanSingle` — the unfolding and the two coordinate pairings.
- `dirMul_eq_dtMul` — **the streaming direction**: at `u = e_j`, `w = −t·e_j` the symbol is `i(η − t k)_j`, so `dirMul` **is** `Limit.dtMul`. This is the hinge of Stage 4: `(0, −t e_j, e_j)` is the image of the physical velocity direction under the derivative of the free-transport change of variables, so `∂_{v_j}` in physical variables becomes `𝒟_t` in profile variables — precisely the multiplier the profile equation contracts the field against.
- `dirMul_eq_gradVCoeff` — **the velocity direction**: at `w = 0` the symbol is `iη_j`, so `dirMul` is `Limit.gradVCoeff` at `α = 0`.
- `fourierModeFDeriv_apply`, `HasMixedGevreyDecay.summable_latticeTermFDeriv`, `HasMixedGevreyDecay.latticeProfileFDeriv_apply`, `HasMixedGevreyDecay.latticeProfile_dirMul` — the differentiated lattice series, evaluated: `ContinuousLinearMap.map_tsum` moves the evaluation inside the series.
- `profileReconstructionFDeriv_apply` — the space-only derivative is the inversion of the symbol-multiplied field.
- `summable_latticeProdTermFDeriv`, `latticeProfileProdFDeriv_apply_time`, `latticeProfileProdFDeriv_apply_space`, `integrable_profileIntegrandProdFDeriv` — the same, for the jointly differentiated series.
- `reconstructionProdFDeriv_apply_time` — **the `∂_t` slot is the inversion of the equation's right-hand side**: whatever `R` is, `∂_t F` is the reconstruction of `R`. This is what converts the coefficient equation into a statement about `F`.
- `reconstructionProdFDeriv_apply_space`, `reconstructionProdFDeriv_apply` — the space slots, and an arbitrary direction by linearity.

## Mathematical role

Stage 4 of `_formalization/r8_classical_reconstruction.blueprint.md`. Stage 2 produced the joint
Fréchet derivative as an *integral of continuous linear maps*; to compare it with the coefficient
equation each directional derivative has to be recognized as the double inversion of a
symbol-multiplied field. That is what this module does, and it is bookkeeping:
`ContinuousLinearMap.integral_apply` moves the evaluation inside the velocity integral,
`ContinuousLinearMap.map_tsum` inside the lattice series, and what is left is an equality of
integrands.

## Downstream users

`PhysicalPDE/Multipliers.lean`, `PhysicalPDE/Equation.lean`.

## Compatibility notes

**No integral is ever split.** The two readoffs are taken at `(1, 0, 0)` and `(0, w, u)`
separately, never at a general `(τ, w, u)`; at each of those the other summand of the
differentiated integrand vanishes identically, so both statements are an `integral_congr_ae` and
neither needs additivity of the Bochner integral, which would have cost two more integrability
hypotheses. The general direction is recovered from linearity of the derivative itself.

## Deferred tasks

None.
