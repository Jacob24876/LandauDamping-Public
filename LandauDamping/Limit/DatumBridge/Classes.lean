import LandauDamping.Limit.DatumBridge.Datum
import LandauDamping.Limit.DatumRadius

/-!
# The datum bridge, Layer D — the three admissibility classes, from a literal `h_in`

This is what `MATH-R10-datum-physical-bridge` asks for: `Limit.MomentData`, `Limit.GevData` and
`Limit.InitialClass` **built** from a physical initial perturbation
`h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ` meeting `thm:MV`'s displayed Gevrey moment bound,
rather than carried as binders at an abstract coefficient family. The datum family is

    f_in := Limit.physCompetitorFamily h_in ,

the *same* map that the physical-uniqueness packet uses for a competitor's own profile, and the
same one under which the literal Schwartz equilibrium becomes the machinery's equilibrium family
(`Limit.physCompetitorFamily_schwartz`). So the two summands of `thm:MV`'s initial trace
`F(0) = f⁰ + h_in` are read in **one** convention.

## What is built and what is carried

The datum half of both structures is *built*: `hinvel`, `hinsm`, `hinenv`, `hinmono` and `hingev`
are `Limit.PhysicalInitialDatum`'s conclusions. The equilibrium half (`hf0vel`, `hf0sm`, `hf0env`,
`hf0mono`, `hf0gev`) is *carried*, because it is R3's bridge — `Limit.publicEquilibriumClass` and
`Limit.analyticMomentFamilyOfSchwartz` — and not this packet's. The register entry this closes is
the datum-side one; nothing here claims the equilibrium side.

## Regime

Every `d`, every `LDParameters d`, every weight order `r ≥ 2d + 2`, at the parameters' own
radius `λ₁` and exponent `s`. No time, no horizon, no regularization scale, no smallness.

## Source

`cleanLD.tex` `thm:MV` (`:124-126`), the datum hypothesis. The divergence from the display is
`Limit.PhysicalInitialDatum`'s and is transcribed onto this module's page.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## `MomentData` -/

/-- **`Limit.MomentData`'s datum half, built from a literal physical perturbation.**

The four datum fields are `PhysicalInitialDatum`'s conclusions: the naming identity
(`Limit.isVelocityMomentFamily_physCompetitorFamily`), the `C^∞` fibres
(`Limit.contDiff_infty_physCompetitorFamily_fibre`), the polynomial envelope at the public order
`q₀ = d + 1` (`PhysicalInitialDatum.envBound`) and its monotone budget
(`Limit.physDatumConst_mono`). The four equilibrium fields are hypotheses — they are R3's bridge.

Faithfulness: exact given `Limit.PhysicalInitialDatum`, whose own divergence from `thm:MV`'s
display is recorded there. -/
theorem momentData_of_physical {r lam s : ℝ} {Ein Sf0 : ℕ → ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0sm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (hf0env : ∀ α : Fin d → ℕ, EnvBound ((d : ℝ) + 1 + 1) (Sf0 (∑ j, α j)) (f0 α))
    (hf0mono : Monotone Sf0)
    (D : PhysicalInitialDatum r lam s Ein h_in) :
    MomentData d ((d : ℝ) + 1) Sf0 (physDatumConst d r lam s Ein) f0
      (physCompetitorFamily h_in) where
  hf0vel := hf0vel
  hf0sm := hf0sm
  hf0env := hf0env
  hf0mono := hf0mono
  hinvel := D.isVelocityMomentFamily
  hinsm := D.contDiff_fibre
  hinenv := D.envBound
  hinmono := physDatumConst_mono d r lam s D.hmono

/-! ## `GevData` -/

/-- **`Limit.GevData`'s datum half, built from a literal physical perturbation.**

`PhysicalInitialDatum.gevBound` gives the Gevrey envelope at every multi-index with the
`|β|`-dependent constant `physDatumConst d r λ₁ s Ein |β|`; the structure wants one constant on the
retained range `|α| ≤ ⌊m⌋`, and `Limit.physDatumConst_mono` supplies it at `⌊m⌋`.

Faithfulness: exact given `Limit.PhysicalInitialDatum`. -/
theorem gevData_of_physical {P : LDParameters d} {r Gf0 : ℝ} {Ein : ℕ → ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hf0gev : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound P.lam1 P.sstar Gf0 (f0 α))
    (D : PhysicalInitialDatum r P.lam1 P.s Ein h_in) :
    GevData d P Gf0 (physDatumConst d r P.lam1 P.s Ein (Nat.floor P.m)) f0
      (physCompetitorFamily h_in) where
  hf0gev := hf0gev
  hingev := by
    intro α hα
    have hdeg : (∑ i, α i) ≤ Nat.floor P.m := mem_multiIndexLeDeg.mp hα
    exact (D.gevBound α).mono (physDatumConst_mono d r P.lam1 P.s D.hmono hdeg)

/-! ## `InitialClass` -/

/-- **`Limit.InitialClassAt` at the datum radius, from a literal physical perturbation.**

`Limit.initialClassAt_datumRadius_of_classes` at the two structures above. This is the declaration
the trigger of `MATH-R10-datum-physical-bridge` names: `InitialClass`, `MomentData` and `GevData`
all built from a smooth, periodic `h_in` meeting `thm:MV`'s displayed Gevrey moment bound.

Faithfulness: exact given `Limit.PhysicalInitialDatum`. -/
theorem initialClassAt_datumRadius_of_physical {P : LDParameters d} {r Gf0 : ℝ} {Ein Sf0 : ℕ → ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0sm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (hf0env : ∀ α : Fin d → ℕ, EnvBound ((d : ℝ) + 1 + 1) (Sf0 (∑ j, α j)) (f0 α))
    (hf0mono : Monotone Sf0)
    (hf0gev : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound P.lam1 P.sstar Gf0 (f0 α))
    (D : PhysicalInitialDatum r P.lam1 P.s Ein h_in) :
    InitialClassAt P (datumRadius P) (physCompetitorFamily h_in) :=
  initialClassAt_datumRadius_of_classes
    (momentData_of_physical hf0vel hf0sm hf0env hf0mono D)
    (gevData_of_physical hf0gev D)

/-! ## Non-vacuity -/

/-- The mixed analysis map of the zero datum is the zero coefficient field. -/
theorem physCompetitorFamily_zero_fun (α : Fin d → ℕ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily (fun (_ : X d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) α k eta = 0 := by
  simp [physCompetitorFamily_apply, physMomentCoeff, physCoeff, boxCoeff,
    velocityAnalysis_def]

/-- **The datum hypothesis is inhabited** — at the zero perturbation and the zero budget, the
datum-side twin of `Limit.initialClass_zero`.

It shows `Limit.PhysicalInitialDatum` is not an empty class, and no more than that. The
*nondegenerate* witness — a **nonzero** `h_in` meeting every field — is
`Limit.exists_nondegenerate_physicalInitialDatum` (`Limit/DatumBridge/GaussianDatum.lean`). -/
theorem physicalInitialDatum_zero (d : ℕ) {lam s : ℝ} (hlam : 0 ≤ lam) (hs : s ≤ 1) :
    PhysicalInitialDatum (d := d) (2 * (d : ℝ) + 2) lam s (fun _ => 0)
      (fun (_ : X d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) where
  hr := le_refl _
  hlam := hlam
  hs := hs
  hclass := by
    intro K L
    refine ⟨contDiff_const, ?_⟩
    intro α _ j _
    have hzero : physMoment α (fun (_ : X d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
        = fun _ : X d × EuclideanSpace ℝ (Fin d) => (0 : ℂ) := by
      funext p
      rw [physMoment_apply]
      simp
    rw [hzero]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply]
    exact MemLp.zero
  hper := fun _ _ _ => rfl
  hL2 := by
    intro α k
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (2 * (d : ℝ) + 2) lam s k ξ
          * ‖physCompetitorFamily (fun (_ : X d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
              α k ξ‖) ^ 2) = fun _ => (0 : ℝ) := by
      funext ξ
      rw [physCompetitorFamily_zero_fun]
      simp
    rw [hfun]
    exact integrable_zero _ _ _
  hsum := by
    intro N k
    refine le_of_eq ?_
    rw [physicalDatumModeSum]
    refine Finset.sum_eq_zero fun α _ => ?_
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (2 * (d : ℝ) + 2) lam s k ξ
          * ‖physCompetitorFamily (fun (_ : X d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
              α k ξ‖) ^ 2) = fun _ => (0 : ℝ) := by
      funext ξ
      rw [physCompetitorFamily_zero_fun]
      simp
    rw [hfun]
    simp
  hmono := monotone_const

end

end Limit

end LandauDamping
