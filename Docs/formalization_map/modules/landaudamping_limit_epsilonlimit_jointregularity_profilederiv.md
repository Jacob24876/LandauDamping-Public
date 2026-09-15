---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/ProfileDeriv.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.ProfileDeriv
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - fourier-inversion
  - derivative
  - gevrey
---

# The two frequency-side derivatives of the double inversion

## Main definitions

- `velocityInnerCLM` — the complexified velocity-frequency functional `v ↦ ⟪η,v⟫`, the linear map the velocity character differentiates through.
- `fourierModeFDeriv` — the Fréchet derivative of the position character `e_k` at `z`, in closed form: `e_k(z)·i·(k·−)`.
- `latticeTermFDerivBound`, `latticeProfileFDerivConst` — the `z`- and `η`-free majorant of the `k`-th differentiated term, and its total mass.
- `latticeProfileFDeriv` — **the `z`-derivative of the lattice series**, termwise: `∑'_k a(k,η)·D e_k(z)`.

## Main theorems

- `summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow` — **`∑_{k∈ℤ^d}|k|·e^{-c⟨k⟩^s} < ∞`**: one polynomial factor costs one extra order in the comparison, `exp_neg_mul_rpow_le_rpow_neg` at `q = d+2` leaving `⟨k⟩^{-(d+1)}`. The only new summability fact R8 Stage 2 needs.
- `velocityInnerCLM_apply`, `norm_velocityInnerCLM_le`, `continuous_velocityInnerCLM` — the functional's value, its operator norm `≤ ‖η‖` (Cauchy–Schwarz, the complexification isometric) and its continuity in the frequency.
- `hasFDerivAt_velocityMode`, `norm_velocityModeFDeriv_le` — **`D_v e^{i⟪η,v⟫} = e^{i⟪η,v⟫}·i·⟪η,−⟫`**, of norm at most `‖η‖`. The multiplier is `iη`, not `2πiη`.
- `hasFDerivAt_fourierMode'`, `norm_fourierModeFDeriv_le`, `continuous_fourierModeFDeriv` — the position character's derivative at the named closed form, its uniform bound `(2π)^{-d/2}·√d·|k|`, and its continuity in the position.
- `summable_latticeTermFDerivBound_of_pos` — the differentiated majorant is summable, from the two positivity facts alone.
- `HasMixedGevreyDecay.norm_latticeTermFDeriv_le` — each differentiated term is below the majorant, uniformly in `z` and in `η`.
- `HasMixedGevreyDecay.hasFDerivAt_latticeProfile` — **the lattice series may be differentiated termwise in the position**, by `hasFDerivAt_tsum`: a summable bound on the derivatives plus convergence at one point, with no continuity hypothesis at all.
- `HasMixedGevreyDecay.norm_latticeProfileFDeriv_le` — the differentiated series obeys the same Gevrey majorant in `η` as the series itself, with the constant enlarged by the `|k|`-weighted lattice sum.
- `HasMixedGevreyDecay.continuous_latticeProfileFDeriv_freq`, `HasMixedGevreyDecay.continuous_latticeProfileFDeriv_pos` — continuity of the differentiated series in the velocity frequency and in the position.
- `continuousOn_latticeProfileFDeriv_prod` — the differentiated series is jointly continuous in the time and the position, by the same uniform-`tsum` argument as `continuousOn_latticeProfile_prod`.

## Mathematical role

Stage 2c of `_formalization/r8_classical_reconstruction.blueprint.md`. Both differentiations of the
double inversion are Fourier multipliers rather than analysis — `ik` on the position slot and `iη`
on the velocity slot — and both are paid for by the *same* joint Gevrey hypothesis Stage 1 runs on,
because a polynomial factor is absorbed by half the exponential.

The termwise differentiation of the `k`-series is `hasFDerivAt_tsum`, which is the position-slot
instance of the same "a uniform limit of derivatives differentiates the limit" mechanism that
carried P15e's Stage D′ in the time slot. It needs no continuity of anything.

## Downstream users

`JointRegularity/SpaceDeriv.lean`, which assembles the two multipliers by Leibniz and then
differentiates under the velocity integral.

## Compatibility notes

**The `2π` convention.** The multipliers are `ik` and `iη` with no `2π`, because `fourierMode` and
`velocityMode` are this repo's `2π`-free characters (pinned in `Base/FieldTrace/Field.lean` and
`ClassicalReconstruction/Synthesis.lean`). That is the same normalization `Nonlinear.dtSymbol`
carries, which is what will let Stage 4 compare against the coefficient equation term by term.

**`hasFDerivAt_fourierMode` is reused, not re-proved.** `fourierModeFDeriv` is a *name* for the
continuous linear map that landed theorem already produces (`hasFDerivAt_fourierMode'` is `rfl`
over it); only its operator-norm bound is new here, and its proof spends the landed
`norm_realDotCLM_le`.

**The `√d` in `norm_fourierModeFDeriv_le` is not an artefact.** On the sup-normed `X d` the
functional `y ↦ k·y` genuinely has operator norm `∑_j|k_j|`, which exceeds `|k|`; the landed
`ModeDerivatives` docstring records the same point for the iterated bound.

**Nothing here differentiates in the time**, but the `|k|`-weighted lattice sum
`summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow` proved here is reused unchanged by
`JointRegularity/RhsDecay.lean` as the internal-mode sum of the shear, which is what the time
direction turned out to need.

## Deferred tasks

None.
