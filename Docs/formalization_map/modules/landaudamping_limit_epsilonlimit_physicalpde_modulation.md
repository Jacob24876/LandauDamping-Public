---
module_path: LandauDamping/Limit/EpsilonLimit/PhysicalPDE/Modulation.lean
import_path: LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Modulation
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - fourier-inversion
  - epsilon-limit
  - conventions
---

# The modulation law of the double Fourier inversion

## Main definitions

- `latticeChar` — the **unnormalized** lattice character `e^{i k·z}`, without `fourierMode`'s `(2π)^{-d/2}`.
- `coeffShift` — the shear translation `(k, η) ↦ (k − l, η − t·l)` of a coefficient field: the argument shift each term of `Limit.shearDot` applies.

## Main theorems

- `latticeChar_def`, `fourierMode_eq_latticeChar`, `norm_latticeChar`, `continuous_latticeChar` — the normalization isolated in one place, plus the character's modulus and continuity.
- `mixedIntRealDot_add_left`, `latticeChar_add`, `fourierMode_add` — **the character is multiplicative in the mode and `fourierMode` is not**: `e_{k+l}(z) = (2π)^{d/2}e_k(z)e_l(z)`. This is why a convolution identity written against `fourierMode` would carry a stray `(2π)^{d/2}` per shift.
- `velocityMode_add`, `velocityMode_eq_sub_mul` — the velocity character's multiplicativity, which needs no normalization.
- `latticeChar_mul_velocityMode` — **the pullback character**: the position character at `z` times the velocity character at the trace frequency `t·l` is the position character at the characteristic point `z + t·v`. This is the identity that makes `Limit.barePullbackField`'s evaluation at `z + t·v` and `Limit.bareTrace`'s evaluation at `η = t·k` the same convention.
- `latticeProfile_const_mul`, `profileReconstruction_const_mul` — scalar homogeneity of the two legs of the inversion; unconditional.
- `coeffShift_apply`, `latticeProfile_coeffShift`, `profileReconstruction_coeffShift` — **the modulation law**: a shear translation of the coefficient field multiplies its double inversion by the pullback character `e^{i l·(z + t·v)}`.

## Mathematical role

Stage 3/4 of `_formalization/r8_classical_reconstruction.blueprint.md`. The whole nonlinearity of
the `α = 0` profile equation is `Limit.shearDot`, a sheared lattice convolution; the modulation law
is the algebraic fact that turns each of its terms into a modulation of the reconstruction, and
therefore the sheared convolution into a pointwise product in `(z, v)`
(`PhysicalPDE/ShearInversion.lean`).

**Every statement here is unconditional.** The lattice series is a `tsum` and the velocity leg a
Bochner integral, both junk (`0`) off their convergence domains; the two operations used —
reindexing a `tsum` along the group translation `m ↦ m + l`, and the translation invariance of
Lebesgue measure — hold at junk values too. Convergence enters only when these identities are
combined with an interchange, which is the next module's business.

## Downstream users

`PhysicalPDE/Inversion.lean`, `PhysicalPDE/ShearInversion.lean`, `PhysicalPDE/Directional.lean`,
`PhysicalPDE/Density.lean`, `PhysicalPDE/Equation.lean`.

## Compatibility notes

**The `2π` convention, isolated.** `PeriodicSynthesis.fourierMode k z = (2π)^{-d/2}e^{ik·z}` is the
repository's normalized character and is load-bearing in `FieldBound`; it is not multiplicative, so
this module names the genuine character and confines the normalization to
`fourierMode_eq_latticeChar`. The visible consequence, pinned as a theorem in
`PhysicalPDE/Density.lean`, is that `cleanLD.tex`'s physical field is `(2π)^{d/2}·Limit.bareField`.

## Deferred tasks

None.
