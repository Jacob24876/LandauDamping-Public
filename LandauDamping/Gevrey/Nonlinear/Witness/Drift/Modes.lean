import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.Descent

/-!
# P08 Stage C slice S10a — the two one-leg vanishing statements

`RegularizedVP.ShiftedDivIBP` is an integration-by-parts identity over one period box times the
whole velocity space.  The witness discharges it **without a divergence theorem**: the shear field
slides inside `𝒟ₜ` (that is `Witness/Drift.lean`'s `shiftedVelocityDeriv_pullback_mul`), and what
is left is the integral of `𝒟ₜ` applied to a finite sum of *mode ⊗ Schwartz* terms
`e^{i⟪m,z⟫} · ψ(v)`.  This module proves that every such integral is `0`, one leg at a time:

* the **velocity leg** is `∫_{ℝ^d} ∂_{v_j} ψ = 0` for a Schwartz `ψ`, proved through the Fourier
  transform at frequency `0` — no fundamental theorem of calculus and no Fubini with boundary;
* the **position leg** is `∫_{Q_d} ∂_{z_j} e^{i⟪m,z⟫} = i m_j ∫_{Q_d} e^{i⟪m,z⟫} = 0`, proved by
  **mode orthogonality** — at `m ≠ 0` the mode integrates to zero, and at `m = 0` the prefactor
  `m_j` is zero.  This is what keeps the slice out of `Measure.pi` slicing.

The two combine because `𝒟ₜ` maps a mode ⊗ Schwartz term to another one:
`𝒟ₜ (e_m ⊗ ψ)_j = e_m ⊗ (∂_jψ − i t m_j ψ)`, and the product integral of that factorizes.

**No `alignment:` rows.** No labelled statement is formalized here; every blueprint item of this
slice carries `faithfulness: helper`.

## Promotion note

`integral_euclidCoordDerivX_schwartz_eq_zero` and `schwartzMul` mention no Landau-damping object.
Measured absent from `AnalysisBase`, from this repository and from Mathlib (the nearest,
`SchwartzMap.integral_smul_lineDerivOp_right_eq_neg_left`, needs *two* Schwartz factors, so
`g ≡ 1` is not available).  They live here because the slice needed them and the cross-repository
round trip is a scheduled batch (`PROM-P08-base`) — the same arrangement as
`Gevrey/Background/Tensor.lean`.  (`Witness/Lift.lean`'s `coordDerivX_finset_sum` used to be the
other example; it was **moved** to `Base/CoordSobolev/LeibnizProduct.lean` and generalized, and it
now travels with `M-batch`/`M-4-pile` rather than with `PROM-P08-base`.)
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier SchwartzMap LineDeriv

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ}

/-! ## The lattice mode on the `2π`-cover -/

/-- The lattice mode read on the `2π`-cover: `boxMode m y = e^{i⟪m,y⟫}`.

This is `UnitAddTorus.mFourier m ∘ Internal.TorusBox.boxToTorus`, named because the whole slice is
bookkeeping about it. -/
def boxMode (m : Fin d → ℤ) (y : Geometry.X d) : ℂ :=
  UnitAddTorus.mFourier m (Internal.TorusBox.boxToTorus y)

theorem boxMode_def (m : Fin d → ℤ) (y : Geometry.X d) :
    boxMode m y = UnitAddTorus.mFourier m (Internal.TorusBox.boxToTorus y) := rfl

/-- The mode in closed form, with **no `2π`** — that constant is exactly what the `boxToTorus`
normalization `x ↦ x/(2π)` removes. -/
theorem boxMode_eq_exp (m : Fin d → ℤ) (y : Geometry.X d) :
    boxMode m y = Complex.exp (Complex.I * modeCLM m y) := by
  rw [boxMode, Internal.TorusBox.mFourier_boxToTorus, modeCLM_apply]

theorem continuous_boxMode (m : Fin d → ℤ) : Continuous (boxMode (d := d) m) := by
  have h : boxMode (d := d) m = fun y => Complex.exp (Complex.I * modeCLM m y) :=
    funext fun y => boxMode_eq_exp m y
  rw [h]
  exact Complex.continuous_exp.comp (continuous_const.mul (modeCLM m).continuous)

theorem norm_boxMode (m : Fin d → ℤ) (y : Geometry.X d) : ‖boxMode m y‖ = 1 := by
  rw [boxMode_eq_exp, modeCLM_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The mode is a character of the lattice. -/
theorem boxMode_add (a b : Fin d → ℤ) (y : Geometry.X d) :
    boxMode (a + b) y = boxMode a y * boxMode b y := by
  rw [boxMode_eq_exp, boxMode_eq_exp, boxMode_eq_exp, ← Complex.exp_add, ← mul_add]
  congr 2
  rw [modeCLM_apply, modeCLM_apply, modeCLM_apply, ← Complex.ofReal_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  ring

theorem boxMode_neg (a : Fin d → ℤ) (y : Geometry.X d) :
    boxMode (-a) y = conj (boxMode a y) := by
  rw [boxMode_eq_exp, boxMode_eq_exp, modeCLM_apply, modeCLM_apply, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h : (∑ i, ((-a) i : ℝ) * y i) = -(∑ i, (a i : ℝ) * y i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  rw [h, Complex.ofReal_neg]
  ring

/-- **The shear split of the mode.** Along the free-transport flow `x = z + t·v` a mode factors
into its position mode times a *chirp* in velocity — which is a temperate multiplier, hence keeps
the Schwartz velocity factor Schwartz. -/
theorem boxMode_transport (a : Fin d → ℤ) (t : ℝ) (z v : Geometry.X d) :
    boxMode a (z + t • v)
      = boxMode a z * chirp (t • latticeToEuclidean a) (CoordSobolev.toEuclid d v) := by
  rw [boxMode_eq_exp, boxMode_eq_exp, chirp, ← Complex.exp_add, modeCLM_apply, modeCLM_apply,
    ← mul_add, ← Complex.ofReal_add]
  congr 2
  congr 1
  have hinner : (inner ℝ (t • latticeToEuclidean a) (CoordSobolev.toEuclid d v) : ℝ)
      = ∑ i, t * (a i : ℝ) * v i := by
    rw [real_inner_euclidean_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.smul_apply, latticeToEuclidean_apply, CoordSobolev.toEuclid_apply_coord,
      smul_eq_mul]
  rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## The position leg — mode orthogonality on the source box -/

/-- **Mode orthogonality on the `2π` box.** A nonzero mode integrates to `0` over one period box.

This is `Background.integral_mFourier` (the mass-1 torus statement) transported by the measure
bridge `Internal.TorusBox.integral_torus_eq_inv_boxVolume_smul_integral_box`; the `(2π)^d` that
bridge produces is invertible and therefore cancels. -/
theorem integral_sourceBox_boxMode (m : Fin d → ℤ) (hm : m ≠ 0) :
    (∫ y in Internal.TorusBox.sourceBox d, boxMode m y) = 0 := by
  have hbridge := Internal.TorusBox.integral_torus_eq_inv_boxVolume_smul_integral_box
    (UnitAddTorus.mFourier m)
  have htorus : (∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier m x) = 0 := by
    have h := Background.integral_mFourier m
    rw [if_neg hm] at h
    exact h
  rw [htorus] at hbridge
  have hpos : ((2 * Real.pi) ^ d : ℝ) ≠ 0 := by positivity
  have hne : (((2 * Real.pi) ^ d : ℝ))⁻¹ ≠ 0 := inv_ne_zero hpos
  have hsmul := hbridge.symm
  rw [smul_eq_zero] at hsmul
  rcases hsmul with h | h
  · exact absurd h hne
  · exact h

/-- **V54.** The position leg of `𝒟ₜ` integrates to `0` over one period box, for **every** mode:
at `m ≠ 0` by orthogonality, at `m = 0` because the prefactor `m_j` is `0`. -/
theorem integral_sourceBox_coordDerivX_mFourier_eq_zero (m : Fin d → ℤ) (j : Fin d) (c : ℂ) :
    (∫ y in Internal.TorusBox.sourceBox d, CoordSobolev.coordDerivX j
        (fun y' : Geometry.X d =>
          UnitAddTorus.mFourier m (Internal.TorusBox.boxToTorus y') * c) y) = 0 := by
  have hpt : ∀ y : Geometry.X d, CoordSobolev.coordDerivX j
      (fun y' : Geometry.X d =>
        UnitAddTorus.mFourier m (Internal.TorusBox.boxToTorus y') * c) y
      = (Complex.I * ((m j : ℝ) : ℂ) * c) * boxMode m y := fun y => by
    rw [coordDerivX_mFourier_boxToTorus_mul, boxMode_def]; ring
  have key : (∫ y in Internal.TorusBox.sourceBox d,
      (Complex.I * ((m j : ℝ) : ℂ) * c) * boxMode m y)
      = (Complex.I * ((m j : ℝ) : ℂ) * c)
        * ∫ y in Internal.TorusBox.sourceBox d, boxMode m y :=
    MeasureTheory.integral_const_mul _ _
  simp only [hpt]
  rw [key]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [integral_sourceBox_boxMode m hm, mul_zero]

/-! ## The velocity leg — a Schwartz derivative integrates to zero -/

/-- The source-normalized transform at frequency `0` **is** the integral: `srcFt g 0 = ∫ g`,
with no constant. -/
theorem srcFtCLM_zero_eq_integral (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    CylinderFourier.srcFtCLM d g 0 = ∫ V : EuclideanSpace ℝ (Fin d), g V := by
  rw [CylinderFourier.srcFtCLM_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp

/-- **V53.** A Schwartz coordinate derivative integrates to `0` over the whole velocity space.

**Not a fundamental theorem of calculus.** The proof reads the integral as the source-normalized
transform at frequency `0` and applies the derivative law `srcFt (∂_jψ) η = i η_j · srcFt ψ η`
(`AnalysisBase`'s `srcFtCLM_lineDeriv`) at `η = 0`, where the factor `η_j` vanishes.

Measured absent from `AnalysisBase`, from this repository and from Mathlib. -/
theorem integral_euclidCoordDerivX_schwartz_eq_zero (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (j : Fin d) :
    (∫ V : EuclideanSpace ℝ (Fin d),
      CoordSobolev.euclidCoordDerivX j (ψ : EuclideanSpace ℝ (Fin d) → ℂ) V) = 0 := by
  rw [CylinderFourier.euclidCoordDerivX_schwartz j ψ,
    ← srcFtCLM_zero_eq_integral, CylinderFourier.srcFtCLM_lineDeriv j ψ 0]
  simp

/-! ## Products of Schwartz maps -/

/-- The product of two Schwartz maps, as a Schwartz map: a Schwartz map has temperate growth, so
multiplication by one is a continuous linear operator on `𝓢`. -/
def schwartzMul (g h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (g : EuclideanSpace ℝ (Fin d) → ℂ) h

@[simp] theorem schwartzMul_apply (g h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (V : EuclideanSpace ℝ (Fin d)) : schwartzMul g h V = g V * h V := by
  rw [schwartzMul, SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul]

/-! ## `𝒟ₜ` on a mode ⊗ Schwartz term -/

/-- The velocity factor `𝒟ₜ` produces from a mode ⊗ Schwartz term: `∂_jψ − i t m_j ψ`.  It is
again a Schwartz map, which is the whole reason the class is closed under `𝒟ₜ`. -/
def modeDtSchwartz (t : ℝ) (m : Fin d → ℤ) (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} ψ)
    - ((t : ℂ) * (Complex.I * ((m j : ℝ) : ℂ))) • ψ

theorem modeDtSchwartz_apply (t : ℝ) (m : Fin d → ℤ) (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (V : EuclideanSpace ℝ (Fin d)) :
    modeDtSchwartz t m j ψ V
      = CoordSobolev.euclidCoordDerivX j (ψ : EuclideanSpace ℝ (Fin d) → ℂ) V
        - (t : ℂ) * (Complex.I * ((m j : ℝ) : ℂ)) * ψ V := by
  rw [modeDtSchwartz, SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul,
    CylinderFourier.euclidCoordDerivX_schwartz j ψ]

/-- **`𝒟ₜ` maps a mode ⊗ Schwartz term to a mode ⊗ Schwartz term**, at the *same* mode.

The position leg contributes the clean factor `i m_j` (`coordDerivX_mFourier_boxToTorus_mul`, no
`2π`) and the velocity leg differentiates the Schwartz factor. -/
theorem shiftedVelocityDeriv_boxModeTerm (t : ℝ) (m : Fin d → ℤ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (j : Fin d) (y w : Geometry.X d) :
    CoordSobolev.shiftedVelocityDeriv t
        (fun z v : Geometry.X d => boxMode m z * ψ (CoordSobolev.toEuclid d v)) y w j
      = boxMode m y * modeDtSchwartz t m j ψ (CoordSobolev.toEuclid d w) := by
  have hfun : (fun z v : Geometry.X d => boxMode m z * ψ (CoordSobolev.toEuclid d v))
      = dtLift (fun x V => UnitAddTorus.mFourier m x * ψ V) := rfl
  have hsym : (CoordSobolev.toEuclid d).symm (CoordSobolev.toEuclid d w) = w :=
    (CoordSobolev.toEuclid d).symm_apply_apply w
  rw [hfun]
  rw [← hsym, shiftedVelocityDeriv_dtLift t (fun x V => UnitAddTorus.mFourier m x * ψ V) j y
    (CoordSobolev.toEuclid d w), hsym]
  rw [CoordSobolev.euclidCoordDerivX_const_mul j _ _ ψ.differentiableAt,
    coordDerivX_mFourier_boxToTorus_mul, modeDtSchwartz_apply, ← boxMode_def]
  ring

/-! ## The product integral over the fundamental domain -/

/-- A mode ⊗ Schwartz term is integrable over the cover's reference measure: the mode is bounded
on a *finite* position measure, and the velocity factor is Schwartz. -/
theorem integrable_boxModeTerm (m : Fin d → ℤ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun p : Geometry.X d × Geometry.X d =>
      boxMode m p.1 * ψ (CoordSobolev.toEuclid d p.2)) (boxProdMeasure d) := by
  have hpos : Integrable (boxMode (d := d) m) (Internal.TorusBox.boxMeasure d) := by
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (1 : ℝ))
      (continuous_boxMode m).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun y => le_of_eq (norm_boxMode m y)
  have hvel : Integrable (fun v : Geometry.X d => ψ (CoordSobolev.toEuclid d v))
      (volume : Measure (Geometry.X d)) :=
    (measurePreserving_toEuclidEquiv d).integrable_comp_of_integrable ψ.integrable
  exact hpos.mul_prod hvel

/-- **The product structure of the cover integral.** A mode ⊗ Schwartz term integrates to the
product of a position-box integral and a velocity integral — pure Fubini for a product measure,
with no integrability side condition (`MeasureTheory.integral_prod_mul`). -/
theorem integral_boxProd_boxModeTerm (m : Fin d → ℤ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ p, boxMode m p.1 * ψ (CoordSobolev.toEuclid d p.2) ∂(boxProdMeasure d))
      = (∫ y in Internal.TorusBox.sourceBox d, boxMode m y)
        * ∫ V : EuclideanSpace ℝ (Fin d), ψ V := by
  have hprod := MeasureTheory.integral_prod_mul (μ := Internal.TorusBox.boxMeasure d)
    (ν := (volume : Measure (Geometry.X d))) (boxMode (d := d) m)
    (fun v : Geometry.X d => ψ (CoordSobolev.toEuclid d v))
  calc (∫ p, boxMode m p.1 * ψ (CoordSobolev.toEuclid d p.2) ∂(boxProdMeasure d))
      = (∫ y, boxMode m y ∂(Internal.TorusBox.boxMeasure d))
        * ∫ v : Geometry.X d, ψ (CoordSobolev.toEuclid d v) := hprod
    _ = (∫ y in Internal.TorusBox.sourceBox d, boxMode m y)
        * ∫ V : EuclideanSpace ℝ (Fin d), ψ V := by
        rw [integral_comp_toEuclid (ψ : EuclideanSpace ℝ (Fin d) → ℂ)]
        rfl

/-- **The two legs, combined.** The integral of `𝒟ₜ` of a mode ⊗ Schwartz term over one period box
times the whole velocity space is `0`.

Both factors of the product cannot survive at once: at `m ≠ 0` the position factor vanishes by
orthogonality, and at `m = 0` the velocity factor is `∫ ∂_jψ − 0 = 0`.  This is the statement
`shiftedDivIBP_packet` is assembled from. -/
theorem integral_boxProd_shiftedVelocityDeriv_boxModeTerm (t : ℝ) (m : Fin d → ℤ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (j : Fin d) :
    (∫ p, CoordSobolev.shiftedVelocityDeriv t
        (fun z v : Geometry.X d => boxMode m z * ψ (CoordSobolev.toEuclid d v)) p.1 p.2 j
      ∂(boxProdMeasure d)) = 0 := by
  simp only [shiftedVelocityDeriv_boxModeTerm]
  rw [integral_boxProd_boxModeTerm m (modeDtSchwartz t m j ψ)]
  by_cases hm : m = 0
  · subst hm
    have hvel : (∫ V : EuclideanSpace ℝ (Fin d), modeDtSchwartz t (0 : Fin d → ℤ) j ψ V) = 0 := by
      have hpt : ∀ V : EuclideanSpace ℝ (Fin d), modeDtSchwartz t (0 : Fin d → ℤ) j ψ V
          = CoordSobolev.euclidCoordDerivX j (ψ : EuclideanSpace ℝ (Fin d) → ℂ) V := fun V => by
        rw [modeDtSchwartz_apply]
        simp
      simp only [hpt]
      exact integral_euclidCoordDerivX_schwartz_eq_zero ψ j
    rw [hvel, mul_zero]
  · rw [integral_sourceBox_boxMode m hm, zero_mul]

/-- The same term, integrable — which is what lets a finite sum of them be integrated term by
term. -/
theorem integrable_boxProd_shiftedVelocityDeriv_boxModeTerm (t : ℝ) (m : Fin d → ℤ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (j : Fin d) :
    Integrable (fun p : Geometry.X d × Geometry.X d => CoordSobolev.shiftedVelocityDeriv t
        (fun z v : Geometry.X d => boxMode m z * ψ (CoordSobolev.toEuclid d v)) p.1 p.2 j)
      (boxProdMeasure d) := by
  have hfun : (fun p : Geometry.X d × Geometry.X d => CoordSobolev.shiftedVelocityDeriv t
      (fun z v : Geometry.X d => boxMode m z * ψ (CoordSobolev.toEuclid d v)) p.1 p.2 j)
      = fun p : Geometry.X d × Geometry.X d =>
        boxMode m p.1 * modeDtSchwartz t m j ψ (CoordSobolev.toEuclid d p.2) :=
    funext fun p => shiftedVelocityDeriv_boxModeTerm t m ψ j p.1 p.2
  rw [hfun]
  exact integrable_boxModeTerm m (modeDtSchwartz t m j ψ)

end

end LandauDamping.Nonlinear.Witness
