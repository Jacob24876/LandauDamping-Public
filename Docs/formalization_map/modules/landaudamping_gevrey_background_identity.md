---
module_path: LandauDamping/Gevrey/Background/Identity.lean
import_path: LandauDamping.Gevrey.Background.Identity
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: lem:P07-identity
    declaration: coeff_background_forcing
    status: partial
    divergence: TWO weakenings, and the list is exhaustive. (1) The lemma's **first conclusion**,
      that the velocity-weighted forcing lies in the intersection of the integrable and
      square-integrable classes, is **assumed rather than proved**: the square-integrable class
      arrives as the argument `H` together with the a.e. identification `hH`, and the integrable
      side as `hwint`. Deriving them is the source's Step 1 and needs joint measurability of the
      field synthesis, a separate development. (2) `eq:P07-leibniz` composed with
      `lem:P07-calculus`(i) is carried as the hypothesis `hLeibniz` -- the identification of the
      velocity-weighted profile with the multi-index frequency derivative of the transform of the
      equilibrium, read through iterated Frechet derivatives on the ell-2 carrier. **That
      hypothesis is now discharged**, at the intended derivative family, by
      `Identity/Leibniz.leibniz_srcFourier`; this declaration keeps it as a parameter because it is
      the general form, and the `hLeibniz`-free counterpart is
      `Identity/Leibniz.coeff_background_forcing_deriv`. The discharge costs `ContDiff R inf` of
      the transform where the source gives `C^m` (register entry `MATH-P07-normseam`, restated).
      What is **not** a weakening: the blueprint anticipated an
      almost-everywhere clause and it was beaten -- the identity is pointwise in every lattice point
      and velocity frequency, because it is stated against the pointwise mixed coefficient, which is
      `def:P07-fourier` verbatim.
  - label: eq:P07-identity
    declaration: coeff_background_forcing
    status: partial
    divergence: the display itself, pointwise, with the same two caveats as the previous row -- the
      integrable-and-square-integrable conclusion assumed via `H`/`hH`/`hwint`, and `hLeibniz`
      carried as a parameter, the latter discharged in `Identity/Leibniz.lean` at the cost of
      `ContDiff R inf`. The dot product is the source's **bilinear** contraction over coordinates,
      not the conjugate-linear inner product the blueprint's shorthand suggested.
  - label: eq:P07-identity-mod
    declaration: norm_coeff_background_forcing_le
    status: proved
    divergence: pointwise, and derived from the equality by the discrete Cauchy-Schwarz inequality
      for the bilinear contraction, exactly as the source's proof does.
  - label: eq:P07-identity-mod
    declaration: coeff_background_forcing_le
    status: proved
    divergence: the same bound in the shape slice 5 consumes, an a.e. statement on the coefficient
      measure with the field written as the field symbol of `eq:P07-field`; the a.e. form is free
      here because the underlying bound is pointwise.
  - label: eq:P07-G
    declaration: coeFn_shear_neg_background
    status: proved
    divergence: the physical reading of the background forcing as the free-transport shear of a
      tensor product, which is what makes the base's affine-shear coefficient identity applicable.
  - label: eq:P07-Efield
    declaration: fieldOfCoeff_apply_eq_torusSynthesis
    status: proved
    divergence: the coordinatewise reading of the field series, so the vector-valued synthesis
      reduces to the scalar one the tensor coefficient formula is stated for.
tags:
  - landau-damping
  - gevrey
  - fourier-identity
  - free-transport-shear
  - background-forcing
  - dominated-convergence
  - asymptotics
---

# P07 slice 6 -- `lem:P07-identity`, the exact Fourier identity for the forcing

`lem:P07-identity`: the mixed Fourier coefficient of the velocity-weighted background forcing
factorizes as the field mode at that lattice point contracted against the velocity-weighted profile,
evaluated at the sheared frequency.

**This is the module that removes the vacuity exposure of slices 1-5.** Until it landed, nothing
proved that a coefficient field satisfying slice 5's hypothesis actually arises from the background
forcing; `coeff_background_forcing_le` is that hypothesis verbatim, and feeding it into
`weightedCoeffSq_background_le` type-checks with no glue.

## Main definitions

- `velocityWeightedGrad` -- the velocity-weighted gradient of the equilibrium, in the word spelling the calculus rules use.

## Main theorems

- `norm_sum_mul_le` -- discrete Cauchy-Schwarz for the **bilinear** coordinate contraction, which is the source's dot product; Mathlib's inner product conjugates its first slot and is therefore not that display.
- `continuous_torusSynthesis`, `summable_norm_coord`, `fieldOfCoeff_apply_eq_torusSynthesis` -- reducing the vector-valued field series to the scalar one.
- `norm_srcKernel`, `continuous_srcKernel`, `integrable_srcKernel_mul` -- the source-convention velocity kernel.
- `mFourierCoeff_sum_torusSynthesis_mul`, `mixedCoeff_tensor_sum` -- the tensor coefficient formula contracted over coordinates.
- `shearMap_neg_apply`, `coeFn_shear_neg`, `coeFn_shear_neg_background` -- **the shear sign**, verified: the shear map subtracts, so the forcing is the shear at *minus* the time, and the base's affine-shear identity then produces the source's shifted argument with no factor of two pi.
- `velocityWeightedGrad_apply`, `srcFourier_velocityWeightedGrad` -- Step 3, converting the velocity weight into a frequency derivative.
- `coeff_background_forcing` -- **`lem:P07-identity`** / **`eq:P07-identity`**, pointwise.
- `coeff_background_forcing_zero` -- the zero mode vanishes, because the field's zero mode does.
- `norm_coeff_background_forcing_le`, `coeff_background_forcing_le` -- **`eq:P07-identity-mod`**, pointwise and in the a.e. shape slice 5 consumes.

## Mathematical role

Steps 1-3 of the source's proof. The base's affine-shear identity already does the shear half, which
is why this is far cheaper than the packet's own estimate suggested; what remains is the tensor
factorization (dominated convergence plus Fubini plus torus orthogonality, in `Background/Tensor`)
and the conversion of the velocity weight (`Background/Calculus`).

## Downstream users

`Gevrey/Background/Estimate.lean` and `Estimate/Pairing.lean`, whose central hypothesis this
discharges.

## Compatibility notes

**The shear sign was the trap and it was checked twice**, once by evaluating the shear map at minus
the time and once by pushing the base's affine-shear identity through the sign rewrite. Both give
the source's shifted argument. No factor of two pi appears anywhere.

**The dot product is bilinear.** The source contracts the field mode against the profile without
conjugation; Mathlib's inner product conjugates its first argument and would therefore *not* be
`eq:P07-identity` literally. The bilinear contraction is used, and the modulus bound is derived from
it by hand -- which is why the modulus rows are `proved` while the equality rows are not.

**Hypotheses taken rather than proved**, each disclosed: summability of the field modes (the source's
own finiteness of the mode sum, supplied by `field_l1_le`); the already-disclosed Mathlib hypothesis
classes of both calculus rules; the integrable half of `ass:P07-f0`(F0a), needed only so a finite
coordinate sum can leave the velocity integral; the square-integrable class of the tensor product
together with its a.e. identification, which is Step 1 and needs joint measurability of the synthesis
-- a separate development; and `hLeibniz`, the one genuine divergence, recorded in the rows above.

## Deferred tasks

- **`MATH-P07-normseam`, now restated.** `hLeibniz` was the consumer-side face of that seam, and it
  **is discharged**: `Identity/Leibniz.lean` bridges the sup-norm/ell-2 change of norm (one Mathlib
  rewrite) and the word-to-multi-index permutation (Clairaut), and
  `coeff_background_forcing_deriv` states this lemma without it. The residue is *finite-order*
  Clairaut: the discharge needs `ContDiff R inf` of the equilibrium's transform where
  `ass:P07-f0`(F0a) supplies `C^m`.
- **Step 1 is assumed, not proved.** The lemma's first conclusion -- that the velocity-weighted
  forcing is integrable and square-integrable -- enters as `H`/`hH` and `hwint`. Discharging it needs
  joint measurability of the field synthesis on the mixed carrier plus a transported bound; both
  equality rows stay `partial` until then, independently of `hLeibniz`.
- No `sorry`/`admit`/`axiom`.
