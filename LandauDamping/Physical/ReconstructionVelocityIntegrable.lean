import LandauDamping.Physical.CompetitorFibre

/-! # Pointwise velocity integrability from the physical Sobolev class -/

namespace LandauDamping.Limit

open CylinderFourier Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-- Under the completion-level Sobolev budgets, every position fibre is velocity-integrable.
This specializes the position-Sobolev dominating envelope with `N = d + 1`. -/
theorem integrable_fibre_of_completion_bounds {K L : ℕ}
    (hK : 2 * (d + 1) + 1 ≤ K) (hL : d < 2 * L)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) (x : X d) :
    Integrable (u x) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  apply integrable_fibre_of_memPhysHkEll (d + 1) (by omega) (by omega) hK hL hper hu

end

end LandauDamping.Limit
