---
module_path: LandauDamping/Limit/EpsilonLimit/PhysicalPDE/ShearInversion.lean
import_path: LandauDamping.Limit.EpsilonLimit.PhysicalPDE.ShearInversion
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - fourier-inversion
  - epsilon-limit
  - nonlinearity
---

# The sheared convolution inverts to a pointwise product

## Main definitions

- `shearComponent` — the `l`-th term of `Limit.shearDot`, as a coefficient field in its own right; `shearDot` is its `l`-series by definition.
- `shearFieldMass` — `∑_j ‖E(l)_j‖`, the `ℓ¹` summand of every estimate here.

## Main theorems

- `latticeProfile_finsetSum`, `profileReconstruction_finsetSum` — additivity of the two legs over a finite family, given termwise summability and integrability.
- `HasMixedGevreyDecay.summable_latticeTerm_coeffShift`, `HasMixedGevreyDecay.integrable_latticeProfile_coeffShift`, `HasMixedGevreyDecay.integrable_profileIntegrand_coeffShift`, `HasMixedGevreyDecay.integral_norm_latticeProfile_coeffShift_le` — a shear-translated field stays in range of both legs, with an `l`-independent `L¹` bound (translation invariance of Lebesgue measure).
- `shearDot_eq_tsum_shearComponent`, `shearFieldMass_nonneg`, `summable_shearFieldMass`, `summable_shearTerm_component` — the decomposition and its bookkeeping.
- `latticeProfile_shearComponent`, `profileReconstruction_shearComponent` — each component inverts to a modulated finite combination, by the modulation law.
- `summable_shearProdMajorant`, `norm_shearComponent_term_le` — the `(l, k)`-majorant, summable because the lattice shear `(l, k) ↦ (l, k − l)` turns it into a product family.
- `latticeProfile_shearDot` — **interchange 1**, `k` against `l`, by `Summable.tsum_comm'`.
- `profileReconstruction_tsum_shearComponent` — **interchange 2**, `l` against the `η`-integral, by `integral_tsum_of_summable_integral_norm`.
- `profileReconstruction_shearDot` — **the theorem**: `profileReconstruction (shearDot t E u) z v = ∑_j (∑_l E(l)_j e^{i l·(z+t·v)})·profileReconstruction (u j) z v`.

## Mathematical role

The packet's analysis. `Limit.shearDot` is the Fourier representation of the *only* nonlinearity of
`eq:unreg-profile`; this module proves it inverts to an honest pointwise product with the
free-transport pullback of the torus field. Everything else in the passage from the coefficient
equation to the physical PDE is the chain rule.

The two hypotheses are exactly `Summable (fun l => ‖E l j‖)` and
`HasMixedGevreyDecay (u j) C λ s`, and both are discharged unconditionally at the `ε`-limit in
`PhysicalPDE/Equation.lean` — through `PhysicalPDE/Density.lean` and
`PhysicalPDE/Multipliers.lean` respectively.

## Downstream users

`PhysicalPDE/Equation.lean`.

## Compatibility notes

The character that appears in the answer is `latticeChar`, the unnormalized `e^{i l·x}`, and that
is forced rather than chosen: `shearDot` is a plain lattice convolution, and a plain convolution is
diagonalized by the multiplicative character. `PhysicalPDE/Density.lean` pins the resulting
`(2π)^{d/2}` against `Limit.bareField` as a theorem.

The three scalar hypotheses `0 < lam`, `0 < s`, `0 ≤ C` are carried explicitly rather than read off
`hu 0`, so the statements are also true (vacuously) at `d = 0`, where `Fin d` is empty.

## Deferred tasks

None.
