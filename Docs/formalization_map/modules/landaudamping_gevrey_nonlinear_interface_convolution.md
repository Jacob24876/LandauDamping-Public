---
module_path: LandauDamping/Gevrey/Nonlinear/Interface/Convolution.lean
import_path: LandauDamping.Gevrey.Nonlinear.Interface.Convolution
namespace: LandauDamping.Nonlinear
dependency_layer: HarmonicAnalysis
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-prodfourier2
    declaration: srcCoeffIntegral_transported_mul
    status: partial
    divergence: the analytic core of the display, stated for a bare coefficient family rather than
      for the packet's field, and with `ass:P08-S`'s integrability carried as three explicit
      hypotheses (slicewise integrability, integrability of the slice coefficients in velocity, and
      a mode-uniform `L^1` bound on them). The lattice sum runs over the whole lattice rather than
      the punctured one, which agrees with the source at the packet's field because its zero mode
      vanishes. The field-facing form is `prod_plain_of_shear`. **Weakened 2026-08-07 (gate G2-a):**
      the slicewise-integrability hypothesis is now asked for **almost every** velocity rather than
      every velocity, which is where it was already spent - inside the `almost-every v` step of the
      proof - and is the only form an `L^2`-class profile can supply.
  - label: eq:P08-prodfourier
    declaration: srcCoeffIntegral_transported_sum_mul
    status: partial
    divergence: the analytic core of the profile-derivative display **minus its scalar factor**. What
      is proved here is the finite-sum (dot-product) shifted convolution for an arbitrary family of
      profiles; the source's factor `i(eta - tk)` is supplied afterwards, from the coefficient-side
      symbol characterization together with `dtSymbol_shift`, in `prod_deriv_of_shear`. As with the
      plain display the coefficient families are bare rather than the packet's field, the standing
      regularity is carried as three explicit hypotheses per component with a mode-uniform bound, and
      the lattice sum runs over the whole lattice rather than the punctured one. **Weakened
      2026-08-07 (gate G2-a):** the slicewise-integrability hypothesis is now asked for **almost
      every** velocity per component rather than every velocity; the finitely many null sets are
      merged by `ae_all_iff` before the single `almost-every v` step that spends them.
tags:
  - landau-damping
  - harmonic-analysis
  - torus-fourier
  - modulation
  - convolution
  - shear
  - promotion-candidate
---

# P08 slice 7, gate G2-B -- product with a transported Fourier series is a shifted convolution

The analytic core of the discharge. Multiplying by a torus Fourier series convolves the lattice
index; evaluating that series along the free-transport characteristic inserts a velocity phase,
which is what shifts the velocity frequency.

## Main theorems

- `norm_exp_I_mul_ofReal` -- unit modulus of a phase written with the real factor on the right, which is the order every phase in this packet uses. Mathlib has only the other order.
- `mFourierCoeff_mFourier_mul_fun` -- **the modulation law**, `\widehat{e_l g}(k) = \hat g(k-l)`. Absent from Mathlib and from both repositories.
- `integral_mFourier_neg_mul_mFourier_mul` -- the same statement in the shape the dominated-convergence step produces.
- `mFourierCoeff_torusSynthesis_mul_fun` -- **the convolution law**, the position leg of the product display. Also absent everywhere.
- `summable_conv_coeff` -- absolute convergence of the convolution series.
- `torusSynthesis_shift` -- **where the shear sign is spent**: the free-transport characteristic turns the series into the same series with coefficients modulated by the velocity phase.
- `srcKernel_mul_phase` -- that phase folds into the source-normalized kernel as a shift of the velocity frequency.
- `srcCoeffIntegral_transported_mul` -- the two legs composed: the mixed coefficient of a profile times a transported series is the shifted convolution.
- `norm_srcCoeffIntegral_le`, `summable_conv_srcCoeffIntegral` -- the mode-uniform slice bound passes to the mixed coefficient, uniformly in the shifted frequency, and the convolution series therefore converges absolutely at the mixed coefficient.
- `summable_prod_of_finite_left`, `mFourierCoeff_finset_sum`, `mFourierCoeff_sum_transported_mul` -- the three additivity facts a *finite sum* of transported products needs: summability over a product index whose left factor is finite, finite additivity of the torus coefficient, and the position leg of the dot-product display.
- `srcCoeffIntegral_transported_sum_mul` -- the finite-sum (dot-product) generalization of the previous display, and the analytic core of the profile-derivative one.

**Moved out 2026-08-07 (gate G4-c-i).** `norm_mFourierCoeff_le` -- every Fourier coefficient is
bounded by the function's `L^1` norm, the torus measure having mass one, with no integrability
hypothesis and constant `1` -- was declared here and is now
`CylinderFourier.norm_mFourierCoeff_le` in `LandauDamping/Base/TorusLineDeriv/Engine.lean`. It was
misfiled: the statement mentions no field, no profile and no Landau-damping object, and
`Base/CylinderEnvelope.lean` needs it. The single citation that changed in the move is
`Background.norm_mFourier_apply` to the identical `CylinderFourier.norm_mFourier_apply`. This
module's two use sites are unchanged (the name resolves through `open CylinderFourier`); the
statement is unchanged.

## Mathematical role

`Background.mFourierCoeff_torusSynthesis_mul` (in `Gevrey/Background/Tensor.lean`) is the
**degenerate case** of the convolution law, where the second factor does not depend on position and
the convolution collapses to its single diagonal term. That is what P07 needed, because its
forcing term is a tensor product. P08's nonlinearity is not a tensor product -- both factors depend
on position -- so the full convolution is required, and it is what did not exist.

The proof is the degenerate case's, with the constant second factor replaced by an integrable one:
on the mass-one torus the dominating series is the product of the summable coefficient modulus with
the `L^1` norm of the second factor, so the same dominated-convergence interchange applies. The
velocity leg is a second interchange, dominated by the mode-uniform coefficient bound.

The dot-product form is not a corollary of the scalar one. Because the mixed coefficient is an
integral of an integral, summing over the field components would ordinarily carry its own
integrability side conditions; the proof sidesteps them by **reindexing the velocity interchange over
the product of the component index with the lattice** and applying dominated convergence once, then
splitting the double sum afterwards. The component index being finite is what makes the product
family summable from the per-component majorants, and it is the only place finiteness is used.

## The shear sign

`torusShift` added to the position argument is the shear at the **negative** time, per
`shearMap_neg_apply`; the phase it produces carries a plus sign, and folding it into the kernel
turns the velocity frequency into a **difference**. That is the source's display, and it is the
first of the two sign checks the blueprint requires. It is a confirmation against P07's pinned
convention, not a fresh determination.

## Downstream users

`Interface/Discharge.lean`.

## Compatibility notes

- Every statement is pointwise, against `srcCoeffIntegral` rather than the `Lp`-based coefficient.
- The kernel-modulus and kernel-integrability facts are reused from
  `Gevrey/Background/Identity.lean` rather than re-proved.

## Deferred tasks

- **Nothing here is Landau-specific.** The modulation law, the convolution law, the coefficient
  bound, the finite additivity of the torus coefficient and the product-index summability lemma are
  general multi-dimensional torus harmonic analysis and belong beside the mixed transform in
  `AnalysisBase`; the transported forms, scalar and dot-product alike, belong beside `affineShear`.
  Promotion candidate, recorded as `PROM-P08-torusconv`, whose scope this run widened by six
  declarations: `norm_srcCoeffIntegral_le`, `summable_conv_srcCoeffIntegral`,
  `summable_prod_of_finite_left`, `mFourierCoeff_finset_sum`, `mFourierCoeff_sum_transported_mul`,
  `srcCoeffIntegral_transported_sum_mul`.
