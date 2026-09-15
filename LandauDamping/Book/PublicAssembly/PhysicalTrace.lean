import LandauDamping.Book.PublicAssembly.GlobalEquilibrium
import LandauDamping.Book.PublicAssembly.CompletionParameters
import LandauDamping.Limit.DatumBridge.InitialTrace

/-!
# The public global theorem with **both** summands of its initial trace literal

`cleanLD.tex`'s `thm:MV` (`:130`) says the solution's initial datum is

    F(0, x, v) = f⁰(v) + h_in(x, v) .

Until now the repository could state only half of that literally.
`Limit.exists_publicGlobalVlasovSolution_physicalEquilibrium` (2026-09-11) put the source's own
`f⁰(v)` in the equilibrium summand; the perturbation summand stayed a coefficient reconstruction,
which is exactly what `MATH-R10-datum-physical-bridge` recorded.

`Limit.exists_publicGlobalVlasovSolution_physical` closes that: at the datum family
`Limit.physCompetitorFamily h_in` the perturbation summand **is** `h_in x v`
(`Limit.profileReconstruction_physCompetitorFamily_zero_eq`), at **every** position and velocity,
so the clause reads character for character as the source's display.

## What it costs

Nothing in the conclusion. The datum enters as a literal `h_in` with
`Limit.PhysicalInitialDatum`; the two datum bundles are built by
`Limit.momentData_of_physical` and `Limit.gevData_of_physical`. What is still carried is the
**equilibrium** half of those bundles (`hf0env`, `hf0mono`, `hf0gev`) — R3's bridge, not this
packet's.

## Regime

Identical to `Limit.exists_publicGlobalVlasovSolution_physicalEquilibrium`, at the dilated
equilibrium `Limit.velocityDilate f0` (which ranges over the same Schwartz equilibria, by
`Limit.velocityDilate_surjective`), plus the datum's weight order `r ≥ 2d + 2`.

## Source

`cleanLD.tex` `thm:MV` (`:105-133`): the existence clause, the everywhere Vlasov equation, and the
initial-datum display, the last now with both summands literal.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

variable {d : ℕ}

/-- **`thm:MV`'s initial-datum display, verbatim**: `F(0,x,v) = f⁰(v) + h_in(x,v)`, with the
source's own Schwartz `f⁰` and the source's own smooth periodic perturbation `h_in`, at every
position and every velocity — together with the existence clause and the everywhere Vlasov
equation of `Limit.exists_publicGlobalVlasovSolution_physicalEquilibrium`.

label: `thm:MV`

Faithfulness: **weaker**, exactly as `Limit.exists_publicGlobalVlasovSolution_physicalEquilibrium`
is (the narrowed exponent range, the strengthened moment order, one horizon family, the carried
equilibrium bundles), *minus* the coefficient-spelled datum, which this theorem removes, *plus*
`Limit.PhysicalInitialDatum`'s own three differences from `thm:MV`'s displayed datum functional
(the sharp Sobolev weight, the all-order moment range, the per-mode reading). -/
theorem exists_publicGlobalVlasovSolution_physical
    {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ))
    (hmCompletion : completionMomentOrder d ≤ m)
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
      (oldMomentBound_of_completion hmCompletion))
    {C_W delta0 Nin Gf0 r : ℝ} {Sf0 Ein : ℕ → ℝ}
    (hCW : 0 < C_W)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfinL2 : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz (velocityDilate f0))
      ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W)
    (hf0env : ∀ alpha : Fin d → ℕ, EnvBound ((d : ℝ) + 1 + 1) (Sf0 (∑ j, alpha j))
      (analyticMomentFamilyOfSchwartz (velocityDilate f0) alpha))
    (hf0mono : Monotone Sf0)
    (hf0gev : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound P.lam1 P.sstar Gf0
      (analyticMomentFamilyOfSchwartz (velocityDilate f0) alpha))
    {h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (Din : PhysicalInitialDatum r P.lam1 P.s Ein h_in)
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0)
      = analyticMomentFamilyOfSchwartz (velocityDilate f0) 0)
    (hinconj : conjRefl (physCompetitorFamily h_in 0) = physCompetitorFamily h_in 0)
    (hNin : mixedL2Norm (physCompetitorFamily h_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      ∀ M : ℝ,
        (∀ T : ℝ, 0 ≤ T → ∀ eps : ℝ, 0 < eps →
          RegClassResidual P eps W ((d : ℝ) + 1) T M (S eps)) →
        ∃ H : GlobalEquationFamily P,
          H.kernel = W
            ∧ H.equilibrium = analyticMomentFamilyOfSchwartz (velocityDilate f0)
            ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                H.globalClassicalSolution 0 x v = f0 v + h_in x v)
            ∧ (∀ t : ℝ, 0 < t → ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
                  HasFDerivAt (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
                      H.globalClassicalSolution p.1 p.2.1 p.2.2) L (t, x, v)
                    ∧ L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
                      + ∑ j : Fin d,
                          physicalField W (H.globalCoeff t) t x j
                            * L ((0 : ℝ), (0 : X d),
                                EuclideanSpace.single j (1 : ℝ)) = 0) := by
  have hm : (d : ℝ) + 4 < (m : ℝ) := oldMomentBound_of_completion hmCompletion
  have hlamP : (0 : ℝ) < P.lam1 := by
    rw [hP]
    simp only [publicLDParameters_lam1]
    linarith
  have hsP : (0 : ℝ) < P.s := by
    rw [hP]
    simp only [publicLDParameters_s]
    linarith
  obtain ⟨S, hS⟩ := exists_publicGlobalVlasovSolution_physicalEquilibrium hd hs_lo hs_hi
    hlam2pos hlam21 hlam10 hM0 hm hP hCW W hW hWconj f0 hfinL2 hmom hdelta0
    (momentData_of_physical (isVelocityMomentFamily_schwartz (velocityDilate f0))
      (fun mm => contDiff_analyticMomentFamilyOfSchwartz (velocityDilate f0) 0 mm)
      hf0env hf0mono Din)
    (gevData_of_physical hf0gev Din) hf0conj hinconj hNin
  refine ⟨S, fun M hres => ?_⟩
  obtain ⟨H, hker, heq0, htrace, hpde⟩ := hS M hres
  refine ⟨H, hker, heq0, fun x v => ?_, hpde⟩
  rw [htrace x v, profileReconstruction_physCompetitorFamily_zero_eq Din hlamP hsP x v]

end Limit

end LandauDamping
