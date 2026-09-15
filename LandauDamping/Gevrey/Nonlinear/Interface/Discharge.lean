import Mathlib
import LandauDamping.Gevrey.Nonlinear.Interface
import LandauDamping.Gevrey.Nonlinear.Interface.Convolution

/-!
# P08 slice 7, gate G2-B — the discharge of `lem:P08-NLfourier`'s product displays

`prod_plain_of_shear`, `prod_deriv_of_shear` and `summable_of_shear` prove the three P02 Packet C
coefficient facts that P08 consumes, from `Interface/Convolution.lean`'s analytic core, rather than
assuming them. Each is the corresponding field of `PacketCFourier` in exactly that field's shape, so
a consumer can be re-pointed from the interface to the theorem without any other change — and
`packetCFourier_of_shear` assembles the three into a **term** of `PacketCFourier d`.

## What is discharged

* **`eq:P08-prodfourier2` — discharged.** `prod_plain_of_shear`.
* **`eq:P08-prodfourier` — discharged.** `prod_deriv_of_shear`, from the finite-sum core
  `srcCoeffIntegral_transported_sum_mul` plus `dtSymbol_shift`.
* **The absolute convergence both displays assert — discharged.** `summable_of_shear`.
* **`PacketCFourier d` is inhabited.** `packetCFourier_of_shear`. Gate G2-B is therefore **fully**
  discharged, and item 65 and every planned consumer are no longer conditional on a structure
  nobody had shown to be inhabited.

The `𝒟ₜ` display does **not** need a bridge between the repository's differential
`CoordSobolev.shiftedVelocityDeriv` and the mixed transform — the carrier seam recorded as
`MATH-P08-Dt-carrier-seam`. `PacketCFourier.prod_deriv` takes `IsDtCoeff t h Dth` as a *hypothesis*,
i.e. the caller supplies the family whose mixed coefficients are the symbol times those of `h`; what
this module owes and pays is the algebra of that symbol, which is `dtSymbol_shift`. Nothing here
touches the seam.

⚠️ **Updated 2026-08-07.** The sentence above used to end "the seam stays open"; it does not.
`Nonlinear.isDtCoeff_of_shiftedVelocityDeriv` (`Gevrey/Nonlinear/DtBridge.lean`) bridges it, so a
caller of `prod_deriv` can now obtain `IsDtCoeff` from the differential operator instead of assuming
it — subject to supplying the two `L²` classes, which nothing in the tree does.

## The sign is checked, and this is where

`prod_plain_of_shear` and `prod_deriv_of_shear` both spell the transported field as
`fieldOfCoeff E (p.1 + torusShift (t • p.2)) j`, and both conclusions produce the frequency shift
`η − t • latticeToEuclidean ℓ`. That the first spelling is `E(t, z + t·v)` is
`shearMap_neg_apply` (P07's `Gevrey/Background/Identity.lean`, where the convention
`shearMap d (−t) (x,v) = (x + t·v, v)` is pinned); that it forces the second is
`Convolution.lean`'s `torusSynthesis_shift` followed by `srcKernel_mul_phase`.

**Composition check, performed and recorded here.** The shift `prod_deriv_of_shear` produces is
literally the same term `η − t • latticeToEuclidean ℓ` that `prod_plain_of_shear` produces, because
both are the shift of the single analytic core (`srcCoeffIntegral_transported_mul` and its
finite-sum generalization `srcCoeffIntegral_transported_sum_mul` place it identically); and
`eq:P08-prodfourier` of `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` writes
`\wideh h_{k-\ell}(\eta-t\ell)`,
the same shift as its neighbour `eq:P08-prodfourier2`. All three agree. The `𝒟ₜ` factor is
`ℓ`-independent for the reason the source's proof gives — `(η − tℓ) − t(k − ℓ) = η − tk` — which is
`dtSymbol_shift`, so no second sign enters with it. **This is the first of the blueprint's two
required shear-sign checks**; the second is owed at item 65 and must be performed independently
there.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-NLfourier`
(`eq:P08-prodfourier`, `eq:P08-prodfourier2`), `def:P08-field`, `ass:P08-S`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier LandauDamping.Background
open scoped ComplexConjugate CylinderFourier

noncomputable section

variable {d : ℕ}

/-- **Gate G2-B, `eq:P08-prodfourier2` — discharged, not assumed.**

`\widehat{E_j(t, z+tv)·h}_k(η) = ∑_ℓ Ê_j(ℓ) · ĥ_{k−ℓ}(η − t·ℓ)`.

This is `PacketCFourier.prod_plain`'s statement verbatim, so it can replace that field at any
consumer. The `ℓ`-sum runs over the whole lattice, which agrees with the source's punctured sum
because `eq:P08-rhoE` sets `Ê(0) = 0`; `ass:P08-S` enters as `ProfileSliceRegular`.

Regime: every `t` (no sign condition), every component `j`, every field family with summable
modulus, every profile whose slices satisfy `ProfileSliceRegular`. **Pointwise** in `(k, η)`. -/
theorem prod_plain_of_shear (t : ℝ) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (j : Fin d)
    (h G : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖E ℓ‖)
    (hreg : ProfileSliceRegular d h)
    (hG : (G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (h : Cylinder d d → ℂ) p)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d G k η
      = ∑' ℓ : Fin d → ℤ,
          E ℓ j * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  obtain ⟨M, hM⟩ := hreg.coeff_l1_bounded
  refine srcCoeffIntegral_transported_mul t (summable_norm_coord hE j) h G
    hreg.slice_integrable hreg.coeff_integrable M hM ?_ k η
  filter_upwards [hG] with p hp
  rw [hp, fieldOfCoeff_apply_eq_torusSynthesis hE]

/-- **Gate G2-B, the absolute convergence of both `ℓ`-sums — discharged, not assumed.**

`∑_ℓ ‖Ê_j(ℓ) · ĥ(k−ℓ, η − t·ℓ)‖ < ∞`, which is the "the `ℓ`-sum absolutely convergent" clause of
`lem:P08-NLfourier`. This is `PacketCFourier.summable`'s statement verbatim.

The field modulus is summable by hypothesis and the mixed coefficient is bounded by
`ass:P08-S`'s mode-uniform `L¹` bound, *uniformly in the shifted frequency* — which is why the bound
has to be bound outside the mode index (`∃ M, ∀ m`) rather than mode by mode.

Regime: every `t` (no sign condition), every component `j`, every `(k, η)`. -/
theorem summable_of_shear (t : ℝ) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (j : Fin d)
    (h : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖E ℓ‖)
    (hreg : ProfileSliceRegular d h)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    Summable fun ℓ : Fin d → ℤ =>
      E ℓ j * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  obtain ⟨M, hM⟩ := hreg.coeff_l1_bounded
  exact summable_conv_srcCoeffIntegral t (summable_norm_coord hE j) h M hM k η

/-- **Gate G2-B, `eq:P08-prodfourier` — discharged, not assumed.**

`\widehat{E(t, z+tv)·𝒟ₜh}_k(η) = ∑_ℓ Ê(ℓ)·i(η − tk) · ĥ_{k−ℓ}(η − t·ℓ)`.

This is `PacketCFourier.prod_deriv`'s statement verbatim, so it can replace that field at any
consumer. Four steps, in order:

1. the finite-sum analytic core `srcCoeffIntegral_transported_sum_mul`, applied with the coefficient
   family `ℓ ↦ Ê(ℓ)_j` and the profiles `𝒟ₜh` — the transported field being rewritten by
   `fieldOfCoeff_apply_eq_torusSynthesis` exactly as in `prod_plain_of_shear`;
2. the hypothesis `IsDtCoeff t h Dth` replaces each `\widehat{𝒟ₜh}(k−ℓ, η−t·ℓ)` by
   `dtSymbol t (k−ℓ) (η−t·ℓ) j · ĥ(k−ℓ, η−t·ℓ)`, and **`dtSymbol_shift`** collapses that symbol to
   the `ℓ`-independent `dtSymbol t k η j` — the one point the source's proof records;
3. the finite `j`-sum passes the `ℓ`-sum by `Summable.tsum_finsetSum`, its per-`j` summability being
   `summable_of_shear` at `𝒟ₜh` transported along step 2;
4. `Finset.sum_mul` collects the `ℓ`-independent scalar `∑_j Ê_j(ℓ)·i(η − tk)_j`.

The `ℓ`-sum runs over the whole lattice, agreeing with the source's punctured sum because
`eq:P08-rhoE` sets `Ê(0) = 0`; `ass:P08-S` enters as `ProfileSliceRegular` on each `𝒟ₜh` component.

Regime: every `t` (no sign condition), every field family with summable modulus, every profile whose
`𝒟ₜ`-image satisfies `ProfileSliceRegular` componentwise. **Pointwise** in `(k, η)`. -/
theorem prod_deriv_of_shear (t : ℝ) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (h : CylinderL2 d d) (Dth : Fin d → CylinderL2 d d) (G : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖E ℓ‖)
    (hreg : ∀ j : Fin d, ProfileSliceRegular d (Dth j))
    (hDt : IsDtCoeff t h Dth)
    (hG : (G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dth j : Cylinder d d → ℂ) p)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d G k η
      = ∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
          * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  classical
  choose M hM using fun j : Fin d => (hreg j).coeff_l1_bounded
  -- Step 1: the finite-sum analytic core, on the `𝒟ₜ`-image components.
  have hcore : srcCoeffIntegral d d G k η
      = ∑ j, ∑' ℓ : Fin d → ℤ,
          E ℓ j * srcCoeffIntegral d d (Dth j) (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
    refine srcCoeffIntegral_transported_sum_mul t (fun j ℓ => E ℓ j)
      (fun j => summable_norm_coord hE j) Dth G
      (fun j => (hreg j).slice_integrable) (fun j => (hreg j).coeff_integrable) M hM ?_ k η
    filter_upwards [hG] with p hp
    rw [hp]
    exact Finset.sum_congr rfl fun j _ => by
      rw [fieldOfCoeff_apply_eq_torusSynthesis hE]
  -- Step 2: `IsDtCoeff` plus `dtSymbol_shift` produce the `ℓ`-independent scalar factor.
  have hsymb : ∀ (j : Fin d) (ℓ : Fin d → ℤ),
      E ℓ j * srcCoeffIntegral d d (Dth j) (k - ℓ) (η - t • latticeToEuclidean ℓ)
        = (E ℓ j * dtSymbol t k η j)
            * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
    intro j ℓ
    rw [hDt j (k - ℓ) (η - t • latticeToEuclidean ℓ), dtSymbol_shift]
    ring
  -- Step 3: the per-component summability, transported across step 2.
  have hsum : ∀ j : Fin d, Summable fun ℓ : Fin d → ℤ =>
      (E ℓ j * dtSymbol t k η j)
        * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := fun j =>
    (summable_of_shear t E j (Dth j) hE (hreg j) k η).congr fun ℓ => hsymb j ℓ
  calc srcCoeffIntegral d d G k η
      = ∑ j, ∑' ℓ : Fin d → ℤ, (E ℓ j * dtSymbol t k η j)
          * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
        rw [hcore]
        exact Finset.sum_congr rfl fun j _ => tsum_congr fun ℓ => hsymb j ℓ
    _ = ∑' ℓ : Fin d → ℤ, ∑ j, (E ℓ j * dtSymbol t k η j)
          * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) :=
        (Summable.tsum_finsetSum fun j _ => hsum j).symm
    _ = ∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
          * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) :=
        tsum_congr fun ℓ => (Finset.sum_mul _ _ _).symm

/-- **Gate G2-B, fully discharged: `PacketCFourier d` is inhabited.**

The three P02 Packet C coefficient identities P08 consumes, assembled from the three theorems above.
Every consumer written against the structure — `NLeps_coeff`, item 65's `eq:P08-commfourier`, and
everything downstream of them — is therefore no longer conditional on an interface nobody had
exhibited a term of.

The witness is at **every** dimension `d`, not at a degenerate one: `prod_deriv` and `summable` bind
a component `j : Fin d`, so a `d = 0` term would prove nothing about either. -/
theorem packetCFourier_of_shear : PacketCFourier d where
  prod_plain := fun t E j h G hE hreg hG k η => prod_plain_of_shear t E j h G hE hreg hG k η
  prod_deriv := fun t E h Dth G hE hreg hDt hG k η =>
    prod_deriv_of_shear t E h Dth G hE hreg hDt hG k η
  summable := fun t E j h hE hreg k η => summable_of_shear t E j h hE hreg k η

end

end LandauDamping.Nonlinear
