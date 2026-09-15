---
module_path: LandauDamping/Gevrey/Background/Tensor.lean
import_path: LandauDamping.Gevrey.Background.Tensor
namespace: LandauDamping.Background
dependency_layer: HarmonicAnalysis
status: production
source: p07-energy-linear-background
tags:
  - landau-damping
  - fourier
  - tensor-product
  - torus-orthogonality
  - dominated-convergence
  - harmonic-analysis
  - d1-promotion-candidate
---

# P07 slice 6 -- the mixed coefficient of a tensor product

Steps 1 and 2 of `lem:P07-identity`'s proof, **minus the shear**: the mixed Fourier coefficient of a
product (a function of position) times (a function of velocity) factorizes as the position
coefficient at that lattice point times the velocity transform.

**No `alignment:` rows.** This is the blueprint's item 26, an unlabelled helper; the source label it
serves is `lem:P07-identity`, whose row lives on the `Identity` page.

## Main definitions

- `torusSynthesis` -- the position field synthesized from its Fourier coefficients, against the unit-torus character family. A `tsum`, hence junk where the coefficients are not summable.

## Main theorems

- `norm_mFourier_apply` -- the characters have modulus one.
- `integral_mFourier` -- torus orthogonality: the integral of a character is one at the zero frequency and zero otherwise.
- `mFourierCoeff_mFourier_mul` -- the coefficient of a single character times a constant is a Kronecker delta.
- `norm_torusSynthesis_le` -- the Weierstrass bound, uniform in position.
- `mFourierCoeff_torusSynthesis_mul` -- the coefficient of the synthesis times a constant, by exchanging the sum with the integral.
- `mixedCoeff_tensor` -- the factorization, **pointwise in every lattice point and velocity frequency**, for an arbitrary velocity profile.
- `mixedCoeff_tensor_toLp` -- the same, phrased for a caller who has the `L2` membership rather than the class.

## Mathematical role

This is the algebraic heart of `lem:P07-identity`: dominated convergence exchanges the mode sum with
the double integral, Fubini splits each term, and torus orthogonality kills all but one mode. The
base's `srcCoeffIntegral` *is* the source's mixed transform `eq:P07-ft` on the nose -- the torus
normalization is already inside the coefficient operator and the velocity kernel is the source's --
so no convention constant appears.

## Downstream users

`Gevrey/Background/Identity.lean`.

## Compatibility notes

**Two hypotheses are taken rather than proved**, and this is deliberate.

1. The `L2` class of the tensor product is an input, either as the class plus an almost-everywhere
   identification or as the membership itself. Deriving it needs measurability of the synthesis,
   i.e. uniform convergence in the space of continuous functions plus a transported `L2` bound --
   a separate development, and Step 1 of the source's proof, so the consumer owns it.
2. Integrability of the velocity profile is **not** needed and is not assumed. The factorization is
   a pull-out of a scalar from a Bochner integral, which is unconditional, so the statement holds
   for an arbitrary profile. That makes the Lean statement *stronger* than the blueprint's, which
   assumed the profile integrable and square-integrable; those hypotheses are needed only to produce
   the `L2` class, i.e. they are subsumed by the first item.

**Scalar versus vector factors.** The blueprint displays the factorization as a Hermitian
contraction of two vector-valued factors. What is proved here is the **scalar** statement; the
vector contraction is a finite sum of instances of it, and assembling that sum is the consumer's
job. This matters for the `Identity` page's row, not for this one.

## Deferred tasks

- Promotion (register entries `M-batch`, `PROM-P07-base`): nothing here mentions a P0x object or any
  Landau quantity; it is general harmonic analysis on the base's carrier and belongs next to the
  module whose coefficient operator it computes.
- No `sorry`/`admit`/`axiom`.
