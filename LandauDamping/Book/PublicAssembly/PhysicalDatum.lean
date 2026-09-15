import LandauDamping.Book.PublicAssembly.GlobalFourClause
import LandauDamping.Limit.DatumBridge.Classes

/-!
# The datum bridge, Layer E — `thm:MV`, all four clauses, at a **literal** physical `h_in`

`Limit.thm_MV_public_global` quantifies its datum over an abstract coefficient family `f^{in}`
together with the two bundles `Limit.MomentData` and `Limit.GevData`; that is the boundary
`MATH-R10-datum-physical-bridge` records. This module removes it on the datum side:
`Limit.thm_MV_public_global_physical` has **the same conclusion**, at

    f^{in} := Limit.physCompetitorFamily h_in ,

quantified over a literal physical perturbation `h_in : X d -> R^d -> C` satisfying
`Limit.PhysicalInitialDatum` — `thm:MV`'s "every smooth `h_in`" plus its displayed Gevrey moment
bound, read through the transform of that very function.

## What moved and what did not

Nothing in the conclusion changed: the four clauses are copied character for character from
`Limit.thm_MV_public_global`, with `f^{in}` replaced by the datum's own coefficient family. The
constants `K_F`, `eps_*`, `C_G` and the scattering constant are still bound **before** the datum,
which is `thm:MV`'s own quantifier order.

What is still carried as a hypothesis is the **equilibrium** half of the two bundles (`hf0env`,
`hf0mono`, `hf0gev`). That half is R3's bridge, not this packet's; the two purely regularity
fields, `hf0vel` and `hf0sm`, are discharged here from the landed
`Limit.isVelocityMomentFamily_schwartz` and `Limit.contDiff_analyticMomentFamilyOfSchwartz`, so
only the two *analytic* equilibrium fields remain.

## Regime

Identical to `Limit.thm_MV_public_global`: every `d >= 1`, every `s in (1/3, 1)`, every
`lam0 > lam1 > lam2 > 0`, every `M0 > d/2 + 1` and `m ≥ 3⌊d/2⌋ + 7`, every average-zero kernel
with the
displayed decay, every Schwartz equilibrium meeting the displayed analytic bounds. The datum's
weight order `r >= 2d + 2` is the only new parameter and it is bound with the datum.

## Source

`cleanLD.tex` `thm:MV` (`:105-160`), with the datum hypothesis (`:124-126`) read on a literal
physical perturbation. The divergence from the displayed datum functional is
`Limit.PhysicalInitialDatum`'s and is unchanged here.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev EnergyBootstrap FieldTrace Filter Geometry MeasureTheory
open MultiIndex PeriodicBox PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

variable {d : ℕ}

/-- **`thm:MV`'s four clauses, quantified over a literal physical initial perturbation.**

`Limit.thm_MV_public_global` with its datum block — the abstract family `f^{in}`, its
`Limit.MomentData` and its `Limit.GevData` — replaced by a physical `h_in` and
`Limit.PhysicalInitialDatum`. The datum family is `Limit.physCompetitorFamily h_in`, the same map
under which the literal Schwartz equilibrium becomes the machinery's equilibrium family
(`Limit.physCompetitorFamily_schwartz`), so both summands of `F(0) = f^0 + h_in` are read in one
convention.

Faithfulness: weaker, exactly as `Limit.thm_MV_public_global` is, plus
`Limit.PhysicalInitialDatum`'s own divergence from the displayed datum functional (the sharp
weight and the all-order moment range). Nothing in the conclusion is weakened. -/
theorem thm_MV_public_global_physical {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ))
    (hmCompletion : completionMomentOrder d ≤ m)
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21
      (oldMomentBound_of_completion hmCompletion))
    {C_W delta0 : ℝ}
    (hCW : 0 < C_W)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfinL2 : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W)
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz f0 0)
      = analyticMomentFamilyOfSchwartz f0 0) :
    ∃ (KF epsStar CG : ℝ) (Cscat : ℝ → ℝ),
      0 ≤ KF ∧ 0 < epsStar ∧ 0 ≤ CG ∧ (∀ M : ℝ, 0 ≤ Cscat M) ∧
      ∀ (Nin Gf0 r : ℝ) (Sf0 Ein : ℕ → ℝ)
        (h_in : X d → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ alpha : Fin d → ℕ, EnvBound ((d : ℝ) + 1 + 1) (Sf0 (∑ j, alpha j))
            (analyticMomentFamilyOfSchwartz f0 alpha)) →
        Monotone Sf0 →
        (∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            GevBound P.lam1 P.sstar Gf0 (analyticMomentFamilyOfSchwartz f0 alpha)) →
        PhysicalInitialDatum r P.lam1 P.s Ein h_in →
        conjRefl (physCompetitorFamily h_in 0) = physCompetitorFamily h_in 0 →
        mixedL2Norm (physCompetitorFamily h_in 0) ≤ Nin →
      ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      ∀ M : ℝ,
        (∀ T : ℝ, 0 ≤ T → ∀ eps : ℝ, 0 < eps →
          RegClassResidual P eps W ((d : ℝ) + 1) T M (S eps)) →
        ∃ H : GlobalEquationFamily P,
          H.kernel = W
            ∧ H.equilibrium = analyticMomentFamilyOfSchwartz f0
            -- clause 1a: the initial datum `F(0) = f⁰ + h_in`
            ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                H.globalClassicalSolution 0 x v
                  = (fourierModeNormalization d : ℂ)⁻¹
                      * profileReconstruction (analyticMomentFamilyOfSchwartz f0 0) (0 : X d) v
                    + (fourierModeNormalization d : ℂ)⁻¹
                        * profileReconstruction ((physCompetitorFamily h_in) 0) x v)
            -- clause 1b: the everywhere physical Vlasov equation, at every `t > 0`
            ∧ (∀ t : ℝ, 0 < t → ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
                  HasFDerivAt (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
                      H.globalClassicalSolution p.1 p.2.1 p.2.2) L (t, x, v)
                    ∧ L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
                      + ∑ j : Fin d,
                          physicalField W (H.globalCoeff t) t x j
                            * L ((0 : ℝ), (0 : X d),
                                EuclideanSpace.single j (1 : ℝ)) = 0)
            -- clause 2: uniqueness, as an implication, on every horizon
            ∧ (∀ (n : ℕ) {M' : ℝ} (U' : UnregProfileSolution P W),
                UnregClass P W ((d : ℝ) + 1) ((n : ℝ) + 1) M' C_W 1 (d + 2) U' →
                analyticMomentFamilyOfSchwartz f0 = U'.f0 →
                (∀ alpha ∈ multiIndexLeDeg d (momentTraceOrder d),
                  H.globalMomentRep alpha 0 = U'.a 0 alpha) →
                ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1),
                  ∀ alpha ∈ multiIndexLeDeg d (momentTraceOrder d),
                    mixedCoeffUncurry (H.globalMomentRep alpha t)
                      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (U'.a t alpha))
            -- clause 2b: a.e. agreement of coefficients is equality of the physical solutions
            ∧ (∀ H' : GlobalEquationFamily P,
                H.equilibrium = H'.equilibrium →
                (∀ t : ℝ, 0 ≤ t →
                  mixedCoeffUncurry (H.globalCoeff t)
                    =ᵐ[coeffMeasure d d] mixedCoeffUncurry (H'.globalCoeff t)) →
                ∀ t : ℝ, 0 ≤ t → ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                  H.globalClassicalSolution t x v = H'.globalClassicalSolution t x v)
            -- clause 3: `thm:MV`'s Landau-damping display for the field of `F` itself
            ∧ (∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
                SourceSmallData P
                    (fun alpha => mixedCoeffUncurry ((physCompetitorFamily h_in) alpha)) eps0 →
                ∀ t : ℝ, 0 ≤ t → ∀ j : Fin d,
                  ∑' k : {k : LatticeVec d // k ≠ 0},
                      ENNReal.ofReal (Real.exp (2 * lam2
                          * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                        * ‖bareFieldCoeff W (H.globalCoeff t) t k.1 j‖ ^ 2)
                    ≤ ENNReal.ofReal (KF * eps0 ^ 2))
            -- clause 4: `thm:MV`'s scattering display, at the source's own rate
            ∧ (∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
                SourceSmallData P
                    (fun alpha => mixedCoeffUncurry ((physCompetitorFamily h_in) alpha)) eps0 →
                (physCompetitorFamily h_in) 0 0 0 = 0 →
                ∃ finf : (Fin d → ℕ) → CoeffIndex d d → ℂ,
                  (∀ alpha : Fin d → ℕ, MemLp (finf alpha) 2 (coeffMeasure d d))
                  -- the limiting profile is itself in `e^{λ₂⟨∇⟩^s}L²`, with norm `≤ C_G ε₀`
                  ∧ (∀ alpha ∈ multiIndexLeDeg d (m - 1),
                      weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam2 s) (finf alpha) ≠ ⊤
                        ∧ gevL2Norm lam2 s (finf alpha) ≤ CG * eps0)
                  -- the displayed difference is a genuine norm, not the `toReal` junk value
                  ∧ (∀ t : ℝ, 0 ≤ t → ∀ alpha ∈ multiIndexLeDeg d (m - 1),
                      weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam2 s)
                          (mixedCoeffUncurry (H.scatCoeff (publicTraceOrder d) t alpha)
                            - finf alpha)
                        ≠ ⊤)
                  ∧ ∀ t : ℝ, 0 ≤ t →
                      (∑ alpha ∈ multiIndexLeDeg d (m - 1),
                          gevL2Norm lam2 s
                            (mixedCoeffUncurry (H.scatCoeff (publicTraceOrder d) t alpha)
                              - finf alpha))
                        ≤ Cscat M * eps0 * Real.exp (-((lam1 - lam2) / 10 * jbr t ^ s))) := by
  obtain ⟨KF, epsStar, CG, Cscat, hKF, hStar, hCG, hCscat, hmain⟩ :=
    thm_MV_public_global hd hs_lo hs_hi hlam2pos hlam21 hlam10 hM0 hmCompletion hP hCW W hW
      hWconj f0
      hfinL2 hmom hdelta0 hf0conj
  refine ⟨KF, epsStar, CG, Cscat, hKF, hStar, hCG, hCscat, ?_⟩
  intro Nin Gf0 r Sf0 Ein h_in hf0env hf0mono hf0gev D hinconj hNin
  exact hmain Nin Gf0 (physDatumConst d r P.lam1 P.s Ein (Nat.floor P.m)) Sf0
    (physDatumConst d r P.lam1 P.s Ein) (physCompetitorFamily h_in)
    (momentData_of_physical (isVelocityMomentFamily_schwartz f0)
      (fun mm => contDiff_analyticMomentFamilyOfSchwartz f0 0 mm) hf0env hf0mono D)
    (gevData_of_physical hf0gev D) hinconj hNin

end Limit

end LandauDamping
