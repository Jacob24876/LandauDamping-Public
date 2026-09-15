---
module_path: LandauDamping/Gevrey/Background/Calculus.lean
import_path: LandauDamping.Gevrey.Background.Calculus
namespace: LandauDamping.Background
dependency_layer: HarmonicAnalysis
status: production
source: p07-energy-linear-background
alignment:
  - label: def:P07-fourier
    declaration: srcFourier
    status: partial
    divergence: only the velocity-side transform of the definition's second sentence, in the
      source's kernel with no factor of two pi; the mixed transform of the definition's first
      display is AnalysisBase's `srcCoeffIntegral`.
  - label: lem:P07-calculus
    declaration: calculus_fourier_deriv
    status: partial
    divergence: Mathlib's hypothesis is integrability of the function, differentiability, and
      integrability of the derivative, rather than the source's membership in the first-order
      integrable Sobolev space; the two coincide for continuously differentiable data but the
      distributional-gradient form is strictly more general and is not available in the library.
  - label: lem:P07-calculus
    declaration: calculus_deriv_fourier
    status: partial
    divergence: Mathlib's hypothesis is integrability of each polynomial moment up to the order in
      play, rather than the source's single weighted integrability condition; the two are equivalent
      but the equivalence is not in the library and is not proved here. The frequency derivative is
      spelled as an iterated Frechet derivative indexed by a word rather than as a multi-index
      coordinate derivative.
tags:
  - landau-damping
  - fourier
  - calculus-rules
  - convention
  - two-pi-dilation
  - harmonic-analysis
  - d1-promotion-candidate
---

# P07 slice 6 -- the two Fourier calculus rules

`lem:P07-calculus`, in the source's own velocity convention.

## Main definitions

- `srcFourier` -- the source-convention velocity transform, defined once as Mathlib's transform composed with the frequency dilation. **This is the single place the two-pi rescaling is routed**, per `rem:P07-inversion` and the blueprint's flag on the dilation.

## Main theorems

- `srcFourier_eq_fourier`, `srcFourier_def`, `srcFourier_apply` -- the convention layer; `srcFourier_apply` exhibits the source's integral verbatim, discharged by the base's dilation lemma.
- `inner_single_one`, `srcFourier_const_mul` -- coordinate and linearity bookkeeping.
- `calculus_fourier_fderiv`, `calculus_fourier_deriv` -- **`lem:P07-calculus`(i)**. The constant is the source's clean imaginary unit with no factor of two pi: the dilation's inverse factor cancels Mathlib's, so `rem:P07-signs` is respected.
- `calculus_contDiff_srcFourier` -- the transform is as smooth as the moment hypothesis allows.
- `calculus_deriv_fourier_apply`, `calculus_deriv_fourier` -- **`lem:P07-calculus`(ii)**, with the source's constant.
- `prod_word_eq_prod_pow_card`, `calculus_deriv_fourier_multiIndex` -- the word-to-multi-index conversion, for a multi-index supplied with a witnessing word.
- `calculus_fourier_velocityMonomial` -- the inverted form, expressing the transform of the velocity-weighted function as a frequency derivative.

## Mathematical role

`lem:P07-calculus`(i) is what identifies the velocity-weighted profile of `eq:P07-identity` with a
frequency derivative of the transform of the equilibrium; `rem:P07-signs` records that a sign slip
in it would change the homogeneity in the frequency and hence the power of the bracket in
`eq:P07-Theta0`, i.e. how many Gevrey norms of the equilibrium the statement requires. Rule (ii)
enters only through a unimodular factor and the assertion that the transform is continuously
differentiable to the order in play.

## Downstream users

`Gevrey/Background/Identity.lean`.

## Compatibility notes

The source's velocity kernel has no factor of two pi; Mathlib's does. The two are **not** related by
a scalar: they differ by a *dilation* of the velocity frequency, as the base's audit finding records.
Pointwise the dilation is free, which is why the constants below are the source's; the hazard is
under a weight, where the dilation moves the weight's argument. That hazard is confined to the
physical restatement and is decided by the blueprint's gate G4-a, not by this module.

The frequency derivative is spelled with iterated Frechet derivatives on the ell-2 carrier, indexed
by words, rather than with `iteratedCoordDerivX`, which lives on the sup-normed carrier. The
multi-index form therefore carries its word as data.

## Deferred tasks

- **`MATH-P07-wordindex`**: the converse existence statement -- that every multi-index of the right
  total degree is realized by some word -- is not proved, so the multi-index form applies to
  multi-indices supplied with a witnessing word.
- Promotion (register entries `M-batch`, `PROM-P07-base`): nothing here is
  Landau-damping-specific; `srcFourier` is the non-Schwartz sibling of the base's
  Schwartz-space source transform and both calculus rules are generic harmonic analysis.
- No `sorry`/`admit`/`axiom`.
