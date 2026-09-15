import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.Field
import LandauDamping.Base.TorusLineDeriv.Multiplier

/-!
# P08 Stage C slice S9 — the descent from the `2π` cover to the cylinder

`Nonlinear.MainData` states its transport gates (`htransport`, `htransportI`) and its two naming
equations `hBw`, `hLBw` through an abstract **descent map**
`descendToHphys : (X d → X d → ℂ) → CylinderL2 d d` taking a function on the `2π`-cover
`Geometry.X d × Geometry.X d` to a class in the ambient Hilbert space.  Nothing in either
repository ever *constructed* such a map: every occurrence of `descendToHphys`, `descend`,
`physRep` or `SepsPhys` in the tree is a hypothesis or a structure field.  This module builds one,
for the functions that are pullbacks along the cover, and discharges
`RegularizedVP.LiftL2Transport` at it.

**No `alignment:` rows.** No labelled statement is formalized here; every blueprint item of this
slice carries `faithfulness: helper`.

## The scalar is forced, not chosen

Writing `descend u := C • ⟦u⟧` and `ulift γ := C' · (box lift)`, the two constraints are

* `C · C' = 1`, from `MainData`'s naming equations `hBw`/`hLBw`, and
* `C'^2 · (2π)^d = 1`, from `RegularizedVP.LiftL2Transport`, because the cover integral over one
  period box carries `(2π)^d` more mass than the mass-1 torus,

whose unique solution is `C = (2π)^{d/2}`, `C' = (2π)^{-d/2}`.  The `(2π)^d` produced by
`Internal.TorusBox.map_boxToCylinder` on the right-hand side of the transport gate is cancelled
by `C^2 = (2π)^d` on the left, so **the constant never appears in the conclusion**.

## The cover is `boxToTorus`, at period `2π`

The cover map is `Internal.TorusBox.boxToTorus` (`x ↦ x/(2π)`), not the `1`-periodic `unitCover`
an earlier design used: `MainData` fixes `P = 2 * Real.pi` on `hper`, `hIBP`, `htransport` and
`htransportI`, and a continuous lift periodic in two incommensurable periods is constant in `z`.
Because the descent goes through `Internal.TorusBox.map_boxToCylinder` and `cylinderMeasure`
rather than through `UnitAddTorus.integral_preimage` at Mathlib's `volume`, the instance diamond
recorded as `MATH-torus-instance` is never met on this route.

## The dimension hypothesis, which the blueprint does not have

`RegularizedVP.fundamentalDomain d P` is `Set.Ico (0 : X d) (fun _ => P) ×ˢ Set.univ`, and
`Set.Ico` on `X d = Fin d → ℝ` is the **Pi-order** interval.  At `d = 0` the order on `X 0` is
trivial, so `0 < c` is false and `Set.Ico 0 c = ∅`: the fundamental domain is empty and every
integral over it is `0`, while the cylinder integral is not.  So `fundamentalDomain_ae_eq`,
`integral_fundamentalDomain_eq_boxVolume_smul` and `liftL2Transport_of_isBoxLift` all carry
`0 < d`.  This is a measured departure from the approved blueprint's V49–V51, which state them
unconditionally; the module page records it.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ}

/-! ## V47 — being a lift along the `2π` cover -/

/-- **V47.** `u : X d → X d → ℂ` is a **box lift** of the class `A : CylinderL2 d d` when some
representative `a` of `A` pulls back along the cover to `u`, i.e. `u y w = a (y/(2π), w)`.

The cover is `Internal.TorusBox.boxToTorus` and the velocity change of norm is
`CoordSobolev.toEuclid`; both are surjective, which is what makes the class `A` unique
(`IsBoxLift.unique`). -/
def IsBoxLift (u : Geometry.X d → Geometry.X d → ℂ) (A : CylinderL2 d d) : Prop :=
  ∃ a : Cylinder d d → ℂ, (A : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] a ∧
    ∀ y w : Geometry.X d, u y w = a (Internal.TorusBox.boxToTorus y, CoordSobolev.toEuclid d w)

/-- **V47.** A function determines the class it is a box lift of. -/
theorem IsBoxLift.unique {u : Geometry.X d → Geometry.X d → ℂ} {A B : CylinderL2 d d}
    (hA : IsBoxLift u A) (hB : IsBoxLift u B) : A = B := by
  obtain ⟨a, haae, hapt⟩ := hA
  obtain ⟨b, hbae, hbpt⟩ := hB
  have hab : a = b := by
    funext p
    obtain ⟨y, hy⟩ := CylinderFourier.surjective_boxToTorus p.1
    have hw : CoordSobolev.toEuclid d ((CoordSobolev.toEuclid d).symm p.2) = p.2 :=
      (CoordSobolev.toEuclid d).apply_symm_apply p.2
    have h1 := (hapt y ((CoordSobolev.toEuclid d).symm p.2)).symm.trans
      (hbpt y ((CoordSobolev.toEuclid d).symm p.2))
    rw [hy, hw] at h1
    exact h1
  subst hab
  exact MeasureTheory.Lp.ext (haae.trans hbae.symm)

/-! ## V48 — the descent map -/

/-- The forced normalization scalar `(2π)^{d/2}` — see the module docstring: it is the unique
solution of the two constraints, not a choice. -/
def descendScalar (d : ℕ) : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2)

theorem descendScalar_pos (d : ℕ) : 0 < descendScalar d :=
  Real.rpow_pos_of_pos (by positivity) _

/-- The one arithmetic fact the transport gate needs: the descent scalar squares to the box
volume, which is exactly the constant `Internal.TorusBox.map_boxToCylinder` produces. -/
theorem descendScalar_sq (d : ℕ) : descendScalar d * descendScalar d = (2 * Real.pi) ^ d := by
  rw [descendScalar, ← Real.rpow_add (by positivity),
    show (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) by ring, Real.rpow_natCast]

open Classical in
/-- The class a function is a box lift of, or `0` if it is not a box lift of anything. -/
def boxClass (u : Geometry.X d → Geometry.X d → ℂ) : CylinderL2 d d :=
  if h : ∃ A, IsBoxLift u A then h.choose else 0

theorem boxClass_eq {u : Geometry.X d → Geometry.X d → ℂ} {A : CylinderL2 d d}
    (h : IsBoxLift u A) : boxClass u = A := by
  classical
  have hex : ∃ A, IsBoxLift u A := ⟨A, h⟩
  simp only [boxClass, dif_pos hex]
  exact hex.choose_spec.unique h

theorem boxClass_eq_zero {u : Geometry.X d → Geometry.X d → ℂ} (h : ¬ ∃ A, IsBoxLift u A) :
    boxClass u = 0 := by
  classical
  simp only [boxClass, dif_neg h]

/-- **V48.** The descent map: the unique class the function is a box lift of, scaled by the forced
`(2π)^{d/2}`.

**The first constructed descent map in either repository** — measured: `descendToHphys`,
`descend`, `physRep` and `SepsPhys` are all hypotheses or structure fields. -/
def descend (u : Geometry.X d → Geometry.X d → ℂ) : CylinderL2 d d :=
  ((descendScalar d : ℝ) : ℂ) • boxClass u

theorem descend_eq {u : Geometry.X d → Geometry.X d → ℂ} {A : CylinderL2 d d}
    (h : IsBoxLift u A) : descend u = ((descendScalar d : ℝ) : ℂ) • A := by
  rw [descend, boxClass_eq h]

theorem isBoxLift_zero : IsBoxLift (fun _ _ : Geometry.X d => (0 : ℂ)) 0 :=
  ⟨fun _ => 0, by
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 (cylinderMeasure d d)] with q hq using hq,
    fun _ _ => rfl⟩

theorem descend_zero : descend (fun _ _ : Geometry.X d => (0 : ℂ)) = 0 := by
  rw [descend_eq isBoxLift_zero, smul_zero]

theorem IsBoxLift.const_mul {u : Geometry.X d → Geometry.X d → ℂ} {A : CylinderL2 d d}
    (h : IsBoxLift u A) (c : ℂ) : IsBoxLift (fun z v => c * u z v) (c • A) := by
  obtain ⟨a, haae, hapt⟩ := h
  refine ⟨fun q => c * a q, ?_, fun y w => congrArg (fun z : ℂ => c * z) (hapt y w)⟩
  filter_upwards [MeasureTheory.Lp.coeFn_smul c A, haae] with q hq1 hq2
  rw [hq1]
  exact congrArg (fun z => c * z) hq2

/-- **V48.** The descent is homogeneous — the form `MainData`'s `hdescendI` needs, at `c = I`. -/
theorem descend_const_mul (c : ℂ) (u : Geometry.X d → Geometry.X d → ℂ) :
    descend (fun z v => c * u z v) = c • descend u := by
  by_cases hu : ∃ A, IsBoxLift u A
  · obtain ⟨A, hA⟩ := hu
    rw [descend_eq (hA.const_mul c), descend_eq hA, smul_comm]
  · by_cases hc : c = 0
    · subst hc
      have h0 : (fun z v : Geometry.X d => (0 : ℂ) * u z v) = fun _ _ => (0 : ℂ) := by
        funext z v; rw [zero_mul]
      rw [h0, descend_zero, zero_smul]
    · have hcu : ¬ ∃ A, IsBoxLift (fun z v => c * u z v) A := by
        rintro ⟨A, hA⟩
        have h1 := hA.const_mul c⁻¹
        have heq : (fun z v : Geometry.X d => c⁻¹ * (c * u z v)) = u := by
          funext z v
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rw [heq] at h1
        exact hu ⟨_, h1⟩
      rw [descend, descend, boxClass_eq_zero hcu, boxClass_eq_zero hu, smul_zero, smul_zero]

/-! ## V49 — the fundamental domain, and the `Set.Ico`-in-Pi-order trap -/

/-- The `Pi`-order interval `Set.Ico 0 c` is the closed box minus its top corner.

⚠️ This is the trap the blueprint flags: `Set.Ico (0 : X d) (fun _ => P)` is **not** the product
`∏ᵢ Set.Ico 0 P`; it is `{x | 0 ≤ x ∧ x < (fun _ => P)}` for the pointwise order, and `x < c`
means `x ≤ c` together with `¬ c ≤ x`, i.e. `x ≠ c` inside the closed box. -/
theorem ico_zero_eq_pi_Icc_diff (d : ℕ) (P : ℝ) :
    Set.Ico (0 : Geometry.X d) (fun _ => P)
      = (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) P) \ {fun _ => P} := by
  rw [show (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) P)
      = Set.Icc (0 : Geometry.X d) (fun _ => P) from Set.pi_univ_Icc _ _]
  exact (Set.Icc_diff_right).symm

private theorem volume_singleton_of_pos (hd : 0 < d) (c : Geometry.X d) :
    (volume : Measure (Geometry.X d)) {c} = 0 := by
  have hset : ({c} : Set (Geometry.X d)) = Set.pi Set.univ fun i : Fin d => ({c i} : Set ℝ) := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]
  rw [hset, volume_pi_pi]
  simp only [Real.volume_singleton]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) rfl

private theorem volume_pi_Icc (d : ℕ) :
    (volume : Measure (Geometry.X d))
        (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) (2 * Real.pi))
      = ENNReal.ofReal (2 * Real.pi) ^ d := by
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

private theorem volume_sourceBox (d : ℕ) :
    (volume : Measure (Geometry.X d)) (Internal.TorusBox.sourceBox d)
      = ENNReal.ofReal (2 * Real.pi) ^ d := by
  rw [Internal.TorusBox.sourceBox, volume_pi_pi]
  simp [Real.volume_Ioc]

/-- **V49, the position leg.** The `Pi`-order interval `[0, 2π)` in `X d` is, up to a null set,
the source box `(0, 2π]^d`.  Both differ from the closed box `[0,2π]^d` by null sets only. -/
theorem ico_ae_eq_sourceBox (hd : 0 < d) :
    Set.Ico (0 : Geometry.X d) (fun _ => 2 * Real.pi)
      =ᵐ[(volume : Measure (Geometry.X d))] Internal.TorusBox.sourceBox d := by
  have hIcc : Internal.TorusBox.sourceBox d
      =ᵐ[(volume : Measure (Geometry.X d))]
        (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    refine MeasureTheory.ae_eq_of_subset_of_measure_ge
      (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self) ?_
      Internal.TorusBox.measurableSet_sourceBox.nullMeasurableSet ?_
    · rw [volume_pi_Icc, volume_sourceBox]
    · rw [volume_pi_Icc]
      exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  have hdiff : ((Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) (2 * Real.pi))
        \ ({(fun _ => 2 * Real.pi : Geometry.X d)} : Set (Geometry.X d)))
      =ᵐ[(volume : Measure (Geometry.X d))]
        (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    refine MeasureTheory.diff_ae_eq_self.2 ?_
    exact measure_mono_null Set.inter_subset_right (volume_singleton_of_pos hd _)
  rw [ico_zero_eq_pi_Icc_diff]
  exact hdiff.trans hIcc.symm

/-- **V49.** The `RegularizedVP` fundamental domain at period `2π` is, up to a null set, the
source box times the whole velocity space.

`0 < d` is necessary: at `d = 0` the Pi order on `X 0` is trivial, `0 < c` is false, and the
interval is **empty** while the source box is everything.  This is the measured departure from the
approved blueprint's V49. -/
theorem fundamentalDomain_ae_eq (hd : 0 < d) :
    RegularizedVP.fundamentalDomain d (2 * Real.pi)
      =ᵐ[(volume : Measure (Geometry.X d × Geometry.X d))]
      (Internal.TorusBox.sourceBox d) ×ˢ (Set.univ : Set (Geometry.X d)) := by
  have hfd : RegularizedVP.fundamentalDomain d (2 * Real.pi)
      = Prod.fst ⁻¹' (Set.Ico (0 : Geometry.X d) (fun _ => 2 * Real.pi)) := by
    rw [RegularizedVP.fundamentalDomain, Set.prod_univ]
  have hbox : (Internal.TorusBox.sourceBox d) ×ˢ (Set.univ : Set (Geometry.X d))
      = Prod.fst ⁻¹' (Internal.TorusBox.sourceBox d) := Set.prod_univ
  rw [hfd, hbox, MeasureTheory.Measure.volume_eq_prod _ _]
  exact MeasureTheory.Measure.quasiMeasurePreserving_fst.preimage_ae_eq (ico_ae_eq_sourceBox hd)

/-! ## V50 — the cover integral -/

/-- The velocity change of norm is volume preserving: `CoordSobolev.toEuclid` is the identity on
`Fin d → ℝ`, and `EuclideanSpace`'s volume is the `Pi` volume. -/
theorem measurePreserving_toEuclid (d : ℕ) :
    MeasurePreserving (CoordSobolev.toEuclid d)
      (volume : Measure (Geometry.X d)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  PiLp.volume_preserving_toLp (Fin d)

/-- The reference measure of the cover in `RegularizedVP`'s own coordinates: one period box in
position, all of velocity space, both with the sup-normed carrier `Geometry.X d`. -/
def boxProdMeasure (d : ℕ) : Measure (Geometry.X d × Geometry.X d) :=
  (Internal.TorusBox.boxMeasure d).prod (volume : Measure (Geometry.X d))

/-- The change of norm on the velocity block, as a measurable equivalence. -/
def toEuclidEquiv (d : ℕ) : Geometry.X d ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  (CoordSobolev.toEuclid d).toHomeomorph.toMeasurableEquiv

theorem measurePreserving_toEuclidEquiv (d : ℕ) :
    MeasurePreserving (toEuclidEquiv d)
      (volume : Measure (Geometry.X d)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  measurePreserving_toEuclid d

/-- Integrating a velocity function through the change of norm changes nothing. -/
theorem integral_comp_toEuclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin d) → E) :
    (∫ v : Geometry.X d, f (CoordSobolev.toEuclid d v)) = ∫ V, f V :=
  (measurePreserving_toEuclidEquiv d).integral_comp' f

/-- The change of norm on the velocity block of the cover, as a measurable equivalence. -/
def coverEquiv (d : ℕ) :
    (Geometry.X d × Geometry.X d) ≃ᵐ (Geometry.X d × EuclideanSpace ℝ (Fin d)) :=
  (MeasurableEquiv.refl (Geometry.X d)).prodCongr (toEuclidEquiv d)

theorem measurePreserving_coverEquiv (d : ℕ) :
    MeasurePreserving (coverEquiv d) (boxProdMeasure d)
      (Internal.TorusBox.boxCylinderMeasure d d) :=
  (MeasurePreserving.id _).prod (measurePreserving_toEuclid d)

/-- **V49, in the form every later integral consumes.** An integral over the fundamental domain
is an integral against `boxProdMeasure`, which is an honest product measure and therefore admits
Fubini and `MeasureTheory.integral_prod_mul`.  `0 < d` is inherited from
`fundamentalDomain_ae_eq`. -/
theorem integral_fundamentalDomain_eq_boxProd (hd : 0 < d) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Geometry.X d × Geometry.X d → E) :
    (∫ p in RegularizedVP.fundamentalDomain d (2 * Real.pi), f p)
      = ∫ p, f p ∂(boxProdMeasure d) := by
  rw [MeasureTheory.setIntegral_congr_set (fundamentalDomain_ae_eq hd),
    MeasureTheory.Measure.volume_eq_prod _ _, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.Measure.restrict_univ, boxProdMeasure, Internal.TorusBox.boxMeasure]

/-- **V50.** An integral of a cover pullback over the fundamental domain is `(2π)^d` times the
integral against the cylinder reference measure.

This is where the box-versus-torus normalization constant is produced; `V51` cancels it against
`descendScalar`.  `0 < d` is inherited from `fundamentalDomain_ae_eq`. -/
theorem integral_fundamentalDomain_eq_boxVolume_smul (hd : 0 < d) {g : Cylinder d d → ℝ}
    (hg : Integrable g (cylinderMeasure d d)) :
    (∫ p in RegularizedVP.fundamentalDomain d (2 * Real.pi),
        g (Internal.TorusBox.boxToTorus p.1, CoordSobolev.toEuclid d p.2))
      = (2 * Real.pi) ^ d * ∫ q, g q ∂(cylinderMeasure d d) := by
  have hmeas : AEStronglyMeasurable g
      (Measure.map (Internal.TorusBox.boxToCylinder d d)
        (Internal.TorusBox.boxCylinderMeasure d d)) := by
    rw [Internal.TorusBox.map_boxToCylinder]
    exact hg.aestronglyMeasurable.smul_measure _
  have hstep1 : (∫ p in RegularizedVP.fundamentalDomain d (2 * Real.pi),
        g (Internal.TorusBox.boxToTorus p.1, CoordSobolev.toEuclid d p.2))
      = ∫ p, g (Internal.TorusBox.boxToTorus p.1, CoordSobolev.toEuclid d p.2)
          ∂(boxProdMeasure d) :=
    integral_fundamentalDomain_eq_boxProd hd _
  have hstep2 : (∫ p, g (Internal.TorusBox.boxToTorus p.1, CoordSobolev.toEuclid d p.2)
        ∂(boxProdMeasure d))
      = ∫ q, g (Internal.TorusBox.boxToCylinder d d q)
          ∂(Internal.TorusBox.boxCylinderMeasure d d) :=
    (measurePreserving_coverEquiv d).integral_comp'
      (fun q => g (Internal.TorusBox.boxToCylinder d d q))
  have hstep3 : (∫ q, g (Internal.TorusBox.boxToCylinder d d q)
        ∂(Internal.TorusBox.boxCylinderMeasure d d))
      = (2 * Real.pi) ^ d * ∫ q, g q ∂(cylinderMeasure d d) := by
    rw [← MeasureTheory.integral_map
      (Internal.TorusBox.measurable_boxToCylinder d d).aemeasurable hmeas,
      Internal.TorusBox.map_boxToCylinder, MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hstep1, hstep2, hstep3]

/-! ## V51 — the transport gate -/

/-- **V51.** `MainData`'s `htransport`, discharged at the constructed descent map: for box lifts,
the real part of the cylinder inner product of the descended classes **is** the cover integral of
`conj u · W` over one period box.

Both sides carry the same `(2π)^d` — the left from `descendScalar ^ 2`, the right from
`Internal.TorusBox.map_boxToCylinder` — and it cancels, which is why **no constant appears in the
conclusion**.

Unlike the approved blueprint's V51, no integrability hypothesis is carried: the product of two
`L²` representatives is integrable by Cauchy–Schwarz (`MeasureTheory.L2.integrable_inner`). -/
theorem liftL2Transport_of_isBoxLift (hd : 0 < d) {u W : Geometry.X d → Geometry.X d → ℂ}
    {A B : CylinderL2 d d} (hu : IsBoxLift u A) (hW : IsBoxLift W B) :
    RegularizedVP.LiftL2Transport (2 * Real.pi) (descend (d := d)) u W := by
  obtain ⟨a, haae, hapt⟩ := hu
  obtain ⟨b, hbae, hbpt⟩ := hW
  have hA : IsBoxLift u A := ⟨a, haae, hapt⟩
  have hB : IsBoxLift W B := ⟨b, hbae, hbpt⟩
  have hptwise : ∀ᵐ q ∂(cylinderMeasure d d),
      (inner ℂ ((A : Cylinder d d → ℂ) q) ((B : Cylinder d d → ℂ) q) : ℂ)
        = conj (a q) * b q := by
    filter_upwards [haae, hbae] with q hq1 hq2
    rw [RCLike.inner_apply, hq1, hq2]
    ring
  have hint : Integrable (fun q => conj (a q) * b q) (cylinderMeasure d d) :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) A B).congr hptwise
  have hinner : (inner ℂ A B : ℂ) = ∫ q, conj (a q) * b q ∂(cylinderMeasure d d) := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae hptwise
  have hlhs : (inner ℂ (descend u) (descend W) : ℂ).re
      = (2 * Real.pi) ^ d * (∫ q, conj (a q) * b q ∂(cylinderMeasure d d)).re := by
    rw [descend_eq hA, descend_eq hB, inner_smul_left, inner_smul_right, hinner,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, descendScalar_sq,
      Complex.re_ofReal_mul]
  have hrhs : (∫ p in RegularizedVP.fundamentalDomain d (2 * Real.pi),
        (conj (u p.1 p.2) * W p.1 p.2).re)
      = (2 * Real.pi) ^ d * ∫ q, (conj (a q) * b q).re ∂(cylinderMeasure d d) := by
    have hfun : ∀ p : Geometry.X d × Geometry.X d,
        (conj (u p.1 p.2) * W p.1 p.2).re
          = (fun q : Cylinder d d => (conj (a q) * b q).re)
              (Internal.TorusBox.boxToTorus p.1, CoordSobolev.toEuclid d p.2) := by
      intro p; rw [hapt, hbpt]
    simp only [hfun]
    exact integral_fundamentalDomain_eq_boxVolume_smul hd hint.re
  have hre : (∫ q, (conj (a q) * b q).re ∂(cylinderMeasure d d))
      = (∫ q, conj (a q) * b q ∂(cylinderMeasure d d)).re :=
    Complex.reCLM.integral_comp_comm hint
  rw [RegularizedVP.LiftL2Transport, hlhs, hrhs, hre]

/-- **V51.** `MainData`'s `htransportI`: the same gate at the argument `i · (𝓕 · 𝒟ₜu)`, which is
what supplies the *imaginary* half of `lem:P08-drift`.  It is `liftL2Transport_of_isBoxLift` at
the box lift `IsBoxLift.const_mul`, so the `descend_const_mul` homogeneity `hdescendI` needs is
the same fact. -/
theorem liftL2Transport_const_mul_of_isBoxLift (hd : 0 < d) (c : ℂ)
    {u W : Geometry.X d → Geometry.X d → ℂ} {A B : CylinderL2 d d}
    (hu : IsBoxLift u A) (hW : IsBoxLift W B) :
    RegularizedVP.LiftL2Transport (2 * Real.pi) (descend (d := d)) u (fun z v => c * W z v) :=
  liftL2Transport_of_isBoxLift hd hu (hW.const_mul c)

end

end LandauDamping.Nonlinear.Witness
