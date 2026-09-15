import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.Data
import LandauDamping.Gevrey.Nonlinear.Main.Data

/-!
# P08 Stage C, slice S12a — the seven identities the datum's assembly needs

`Nonlinear.MainData` has about a hundred fields, and all but seven of them are one lemma of slices
S4–S11 read at the right index.  This module proves the seven that are not, so that
`Gevrey/Nonlinear/Witness.lean`'s `witnessMainData` is a flat list of citations.

The seven:

* `descend_boxLift_witUliftPacket` — `hBw`.  The lift carries the forced `(2π)^{-d/2}` and the
  descent carries `(2π)^{d/2}`; the two cancel, which is what makes the normalization *forced*
  rather than chosen.
* `isBoxLift_skewIntegrand_witUlift` and `descend_skewIntegrand_witUlift` — `hLBw`.  The skew
  integrand at the packet's lift *is* the lift of the transported packet
  (`Packet.skewIntegrand_boxLift`), so the descent of it is the transported element.
* `coeFn_witLBW` — `hLBWfield`.  The two scalars cancel again, this time inside an a.e. identity.
* `isMultCoeff_witBSepsu` — `hSepsLeft`.  `S_ε B u_γ = B S_ε u_γ` is **not** an instance of
  `Packet.isMultCoeff_mulSymbol`: the two packets apply the weight and the regularizer symbol in
  opposite orders, and the identity is that two multiplications commute, read on the coefficient.
* `dtLift_witWw` — `hDtwLift`.  `MainData` states the `𝒟ₜ` characterization at `v^γ · G` rather
  than at the lift of `w_γ`; `Packet.lift_velMul` and `dtLift_velocityMonomial_mul` identify them.

## Regime

Every `d` (the `0 < d` of the drift gates is not needed here), every `m`, every real `ε`, `σ`,
`lam`, `t`, every `τ > 0`, every `ℓ₀`, on `0 ≤ s < 2`.
-/

open MeasureTheory CylinderFourier FieldTrace RegularizedVP
open scoped ComplexConjugate CylinderFourier SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ} {τ ε σ lam s t : ℝ}

/-! ## `hBw` — the descent of the lift is `B w_γ` -/

/-- **`MainData`'s `hBw`.**  The lift carries `(2π)^{-d/2}` and the descent map carries
`(2π)^{d/2}`; their product is `1`, so the descent of the witness's lift is exactly `B w_γ`.
Neither scalar is a choice: `hBw` forces their product to be `1` and `LiftL2Transport` forces the
square of the second times `(2π)^d` to be `1`. -/
theorem descend_boxLift_witUliftPacket (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    descend ((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).boxLift (half_pos hτ))
      = (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).elt (half_pos hτ) := by
  rw [descend_eq (Packet.isBoxLift_boxLift (half_pos hτ)
      (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ)), witUliftPacket,
    Packet.elt_constMul, smul_smul, ← descendScalarC_def,
    descendScalarC_mul_upliftScalarC, one_smul]

/-! ## `hLBw` — the descent of the skew integrand is `L B w_γ` -/

/-- The skew integrand at the witness's lift is a box lift of the transported packet's element. -/
theorem isBoxLift_skewIntegrand_witUlift (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    IsBoxLift
      (skewIntegrand t (witFdrift t ℓ₀)
        ((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).boxLift (half_pos hτ)))
      (((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).transport (half_pos hτ) t ℓ₀).elt
        (half_pos (half_pos hτ))) :=
  ⟨fun q => ((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).transport (half_pos hτ) t ℓ₀).lift
      (half_pos (half_pos hτ)) q.1 q.2,
    Packet.coeFn_elt_eq_lift (half_pos (half_pos hτ)) _,
    fun y w => Packet.skewIntegrand_boxLift (half_pos hτ)
      (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ) t ℓ₀ y w⟩

/-- **`MainData`'s `hLBw`.** -/
theorem descend_skewIntegrand_witUlift (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    descend (skewIntegrand t (witFdrift t ℓ₀)
        ((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).boxLift (half_pos hτ)))
      = (witLBW hτ hs0 hs2 ε σ lam t ℓ₀ γ).elt (half_pos (half_pos hτ)) := by
  rw [descend_eq (isBoxLift_skewIntegrand_witUlift hτ hs0 hs2 ℓ₀ γ), witLBW,
    Packet.elt_constMul, descendScalarC_def]

/-! ## `hLBWfield` — the transport equation at `L B w_γ` -/

/-- **`MainData`'s `hLBWfield`.**  `L B w_γ` is the field times `𝒟ₜ B w_γ`, componentwise: the
two normalization scalars the lift carries cancel inside the a.e. identity, so no constant
survives. -/
theorem coeFn_witLBW (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs2 : s < 2) (ℓ₀ : Fin d → ℤ)
    (γ : Fin d → ℕ) :
    (((witLBW hτ hs0 hs2 ε σ lam t ℓ₀ γ).elt (half_pos (half_pos hτ)) : CylinderL2 d d) :
        Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p =>
        ∑ j, Background.fieldOfCoeff (fieldSymbol (witW (d := d)) (witRho ℓ₀))
            (p.1 + torusShift (t • p.2)) j
          * (((witDtBW hτ hs0 hs2 ε σ lam t ℓ₀ γ j).elt (half_pos hτ) : CylinderL2 d d) :
              Cylinder d d → ℂ) p := by
  have hdt : ∀ j : Fin d,
      ((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).dt t j).elt (half_pos hτ)
        = upliftScalarC d • (witDtBW hτ hs0 hs2 ε σ lam t ℓ₀ γ j).elt (half_pos hτ) := by
    intro j
    rw [witUliftPacket, Packet.dt_constMul, Packet.elt_constMul, witDtBW]
  have hLHS : (witLBW hτ hs0 hs2 ε σ lam t ℓ₀ γ).elt (half_pos (half_pos hτ))
      = descendScalarC d •
        ((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).transport (half_pos hτ) t ℓ₀).elt
          (half_pos (half_pos hτ)) := by
    rw [witLBW, Packet.elt_constMul]
  rw [hLHS]
  have hT := Packet.coeFn_transport (half_pos hτ) (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ) t ℓ₀
  have hsm := MeasureTheory.Lp.coeFn_smul (descendScalarC d)
    (((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).transport (half_pos hτ) t ℓ₀).elt
      (half_pos (half_pos hτ)))
  have hj : ∀ j : Fin d,
      ((((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).dt t j).elt (half_pos hτ) :
          CylinderL2 d d) : Cylinder d d → ℂ)
        =ᵐ[cylinderMeasure d d] fun p => upliftScalarC d
          * (((witDtBW hτ hs0 hs2 ε σ lam t ℓ₀ γ j).elt (half_pos hτ) : CylinderL2 d d) :
              Cylinder d d → ℂ) p := by
    intro j
    rw [hdt j]
    filter_upwards [MeasureTheory.Lp.coeFn_smul (upliftScalarC d)
      ((witDtBW hτ hs0 hs2 ε σ lam t ℓ₀ γ j).elt (half_pos hτ))] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul]
  have hkey : ∀ F X : ℂ, descendScalarC d * (F * (upliftScalarC d * X)) = F * X := by
    intro F X
    calc descendScalarC d * (F * (upliftScalarC d * X))
        = descendScalarC d * upliftScalarC d * (F * X) := by ring
      _ = F * X := by rw [descendScalarC_mul_upliftScalarC, one_mul]
  filter_upwards [hsm, hT, MeasureTheory.ae_all_iff.mpr hj] with p h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3 j]
  exact hkey _ _

/-! ## `hSepsLeft` — the weight and the regularizer symbol commute -/

/-- **`MainData`'s `hSepsLeft`.**  `S_ε B u_γ = B S_ε u_γ`.  This is *not* an instance of
`Packet.isMultCoeff_mulSymbol`: the two packets apply the Sobolev–Gevrey weight and the
regularizer symbol in opposite orders.  On the coefficient side both are multiplications, so the
identity is commutativity of two scalars — read through `Packet.srcCoeffIntegral_elt`, which is
pointwise in `(k, η)`. -/
theorem isMultCoeff_witBSepsu (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs2 : s < 2) (ℓ₀ : Fin d → ℤ)
    (γ : Fin d → ℕ) :
    IsMultCoeff (witSepsSym ε) ((witBuu hτ hs0 hs2 σ lam ℓ₀ γ).elt (half_pos hτ))
      ((witBSepsu hτ hs0 hs2 ε σ lam ℓ₀ γ).elt (half_pos hτ)) := by
  intro k η
  rw [Packet.srcCoeffIntegral_elt (half_pos hτ) _ k η,
    Packet.srcCoeffIntegral_elt (half_pos hτ) _ k η, witBSepsu, witBuu, Packet.weight_Φ,
    Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply, GaussProfile.weight_toSchwartz_apply,
    witSepsu, Packet.mulSymbol_Φ, GaussProfile.mulTemperate_toSchwartz_apply]
  ring

/-! ## `hDtwLift` — the `𝒟ₜ` characterization at the velocity-weighted lift -/

/-- **`MainData`'s `hDtwLift`.**  Item 69 states the `𝒟ₜ` characterization of `w_γ` at the
*velocity-weighted* lift `v^γ · G` rather than at the lift of `w_γ`; `Packet.lift_velMul` and
`Nonlinear.dtLift_velocityMonomial_mul` identify the two, the latter by `rfl`. -/
theorem dtLiftFam_witWw (hτ : 0 < τ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) (j : Fin d)
    (y : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)) :
    (witWw τ ε ℓ₀ γ).dtLiftFam hτ t j (Internal.TorusBox.boxToTorus y) v
      = CoordSobolev.shiftedVelocityDeriv t
          (fun z v' => velocityMonomial γ (CoordSobolev.toEuclid d v')
            * dtLift ((witG τ ε ℓ₀).lift hτ) z v')
          y ((CoordSobolev.toEuclid d).symm v) j := by
  have hL : (witWw τ ε ℓ₀ γ).lift hτ
      = fun x v' => velocityMonomial γ v' * (witG τ ε ℓ₀).lift hτ x v' :=
    Packet.lift_velMul hτ (witG τ ε ℓ₀) γ
  rw [Packet.dtLiftFam_eq_shiftedVelocityDeriv hτ (witWw τ ε ℓ₀ γ) t j y v, hL,
    dtLift_velocityMonomial_mul]

end

end LandauDamping.Nonlinear.Witness
