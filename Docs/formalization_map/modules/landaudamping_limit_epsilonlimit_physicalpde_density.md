---
module_path: LandauDamping/Limit/EpsilonLimit/PhysicalPDE/Density.lean
import_path: LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Density
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - density
  - conventions
---

# The physical density and field, and the two conventions they pin

## Main definitions

- `physicalDensity` — `ρ(t,x) = ∑_k ρ̂(t,k)e^{ik·x}` with `ρ̂ = Limit.bareTrace`, the free-transport trace `b(k, tk)`.
- `physicalField` — `E(t,x)_j = ∑_k Ê(t,k)_j e^{ik·x}` with `Ê = Limit.bareFieldCoeff`; the unnormalized series of P00's `eq:P00-field-fourier`.
- `physicalPullbackField` — `Φ(t,z,v) = E(t, z + t·v)`, the object the sheared convolution inverts to.
- `texFieldCoeff` — `cleanLD.tex`'s field coefficient `(∇W ∗ (ρ − n₀))^(k)_j = i k_j Ŵ(k) ρ̂(t,k)`.

## Main theorems

- `physicalPullbackField_apply` — the `rfl` unfolding.
- `physicalField_eq`, `physicalDensity_eq` — **convention 1, pinned**: the physical field is `(2π)^{d/2}·Limit.bareField`, because `bareField` synthesizes the *unnormalized* coefficients `bareFieldCoeff` against the *normalized* character. The factor is not cosmetic: the shear inversion produces the unnormalized series, so writing the PDE against `bareField` would be off by `(2π)^{d/2}` in the nonlinear term alone.
- `HasMixedGevreyDecay.integral_normalized_pullbackReconstruction` — **the normalization that makes `physicalField` the solution's own field**: `∫ (2π)^{d/2}·h(t,x,v) dv = physicalDensity(t,x)`. This is the identity that forces the `(2π)^{d/2}` in `EpsilonLimitEquationSetup.classicalSolution` — the Vlasov equation is *not* invariant under `f ↦ λf`, so the scaling at which the field appearing in the equation is the solution's own field is unique. Inherits `MATH-R8-velocity-integrability`'s hypotheses.
- `texFieldCoeff_neg` — **convention 2, pinned**: `texFieldCoeff (fun k => −W k) b t = bareFieldCoeff W b t`. This repository's field is `cleanLD.tex`'s `E_f = ∇W ∗ (ρ − n₀)` at the *opposite* kernel, i.e. `E = −∇(W ∗ ρ)`, the physically standard force `−∇φ` and P00's own `eq:P00-field-fourier`.
- `summable_norm_bareFieldCoeff`, `EpsilonLimitSetup.summable_norm_bareFieldCoeff_limit` — **the field coefficients are `ℓ¹`**, from the joint Gevrey decay evaluated on the characteristic line; the `ε`-limit form takes no hypothesis.
- `bareTrace_zero_mode`, `EpsilonLimitEquationSetup.bareTrace_totalMass_eq_initial` — **blueprint Stage 4, item 8**: the density's total-mass Fourier coefficient `ρ̂(t,0)` is constant in time, R5's coefficient-level conservation read through Stage 3's density identification. ⚠ In Fourier form only: the physical `∫_{𝕋^d×ℝ^d}F dx dv` is not statable in this tree, which has no torus integration — the same reason `MeanZero.lean` gives, and `MATH-MAIN-mean-zero` is narrowed to exactly that translation.
- `EpsilonLimitEquationSetup.continuousOn_physicalDensity` — **blueprint Stage 3, item 7**: the physical density is continuous in `(t, x)` simultaneously on the open horizon.

## Mathematical role

Stage 3 of `_formalization/r8_classical_reconstruction.blueprint.md`, items 6 and 7, plus the `ℓ¹`
field bound Stage 4 consumes. `Limit/BareField.lean` carries the density trace and the field on the
Fourier side and synthesizes against the normalized character; `cleanLD.tex`'s classical-solution
definition and P00's displays are about the unnormalized objects. This module names those and
states the two conversion facts as theorems, because both are exactly the kind of silent constant
the blueprint's risk 2 warns about.

## Downstream users

`PhysicalPDE/Equation.lean`.

## Compatibility notes

**The sign is a convention, and the theorem class is invariant under it.** Since
`‖Ŵ(k)‖ ≤ C_W|k|^{-(1+γ)}` is invariant under `W ↦ −W`, the two readings of `thm:MV` are
equivalent; but a statement about one *fixed* kernel is not sign-free, which is why
`texFieldCoeff_neg` is recorded as an identity rather than left in prose.

**The `ℓ¹` bound is new here.** The landed `ℓ¹` bounds of `Limit/CauchyRepair/FieldXlow.lean` are
stated through the `X_low` Sobolev norm and do not apply to the pointwise Gevrey representative;
this module derives the bound from `RhsDecay.norm_bareFieldCoeff_le_of_gevrey` and
`latticeBracket_le_mixedBracket_onLine` instead.

## Deferred tasks

The identification of `physicalDensity` with the honest velocity integral `∫F dv` is
`PhysicalPDE/Inversion.lean`'s `integral_pullbackReconstruction`, and is conditional; see
`MATH-R8-velocity-integrability`.
