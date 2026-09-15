import LandauDamping.Book.PublicAssembly.Global
import LandauDamping.Physical.EquilibriumDilation

/-!
# The public global theorem with the **literal** physical equilibrium in its initial trace

`Limit.exists_publicGlobalVlasovSolution` (`Book/PublicAssembly/Global.lean`) states its
initial-trace clause in the *coefficient-spelled* form

    F(0,x,v) = (fourierModeNormalization d)⁻¹·profileReconstruction (a⁰ 0) 0 v
             + (fourierModeNormalization d)⁻¹·profileReconstruction (f_in 0) x v ,

with `a⁰ = Limit.analyticMomentFamilyOfSchwartz f⁰` left unreduced.  The register entry
`MATH-R10-competitor-coefficient-convention` records why it was left unreduced: the first summand
is `velocitySynthesis (𝓕 f⁰)`, which is **not** `f⁰` but the dilated proxy `(2π)^{−d}f⁰(·/(2π))`,
so no reduction to `f⁰ v` was available and the reading `F(0) = f⁰ + h_in` lived in docstring prose
only.

`Limit.velocityDilate` (`Physical/EquilibriumDilation.lean`) removes the obstruction: it is a
dilation of the Schwartz argument, **onto** `𝓢(ℝ^d_v,ℂ)` — that is
`Limit.velocityDilate_surjective`, proved from the explicit reciprocal dilation
`Limit.velocityDilateInv`, not asserted — and normalized so that
`𝓕(𝒟f⁰) = velocityAnalysis f⁰` exactly.  Reading the landed theorem at `velocityDilate f⁰`
therefore quantifies over precisely the same equilibria, and
`Limit.equilibriumSummand_velocityDilate` collapses the first summand to `f⁰ v` **on the nose**.

## What this module is and is not

It is a *restatement*, not a new theorem: every hypothesis is `exists_publicGlobalVlasovSolution`'s
own, read at `velocityDilate f⁰`, and the proof is that theorem plus one rewrite.  By
`Limit.schwartzProfile_velocityDilate` those hypotheses are conditions on `f⁰` in this
repository's own `2π`-free velocity convention, which is `cleanLD.tex`'s.  It is not a weakening:
`Limit.velocityDilate_surjective` is the proof that no equilibrium is lost.

It does **not** discharge the datum-side counterpart: `f_in` is still abstract coefficient data,
and turning its summand into a physical `h_in(x,v)` is `MATH-R10-datum-physical-bridge`, open and
untouched here.  Nor does it close `MATH-R10-single-horizon` (already closed upstream by
`exists_publicGlobalVlasovSolution`) or the two class-order divergences.

## Faithfulness

`partial`, inheriting `Limit.exists_publicGlobalVlasovSolution`'s recorded divergences verbatim and
adding none: the equilibrium binder still ranges over all of `𝓢(ℝ^d_v,ℂ)`, and the clause is
strictly **more** faithful to `thm:MV`'s display than the form it restates, the equilibrium summand
now being the source's own `f⁰(v)`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- **`thm:MV`'s existence, PDE and initial-trace clauses, with the source's own `f⁰` in the
trace.**

Identical to `Limit.exists_publicGlobalVlasovSolution` in every binder and hypothesis — read at
`Limit.velocityDilate f0`, which ranges over the same Schwartz equilibria by
`Limit.velocityDilate_surjective` — except that the initial-trace clause's equilibrium summand is
the **literal** `f0 v` rather than the coefficient-spelled
`profileReconstruction (analyticMomentFamilyOfSchwartz f0 0) 0 v`.

`Limit.schwartzProfile_velocityDilate` is how to read `hfinL2`: it says `schwartzProfile` of the
dilate is `Limit.velocityAnalysis f0` on the chart, so `hfinL2` and `hmom` are `cleanLD.tex`'s own
weighted `L²` conditions on `f⁰` in the source's `2π`-free convention.

label: `thm:MV`

Faithfulness: **weaker**, exactly as `Limit.exists_publicGlobalVlasovSolution` — one of `thm:MV`'s
four clauses, at the repository's already disclosed coefficient-datum boundary
(`MATH-R10-datum-physical-bridge`, which owns the *perturbation* summand) and parameter narrowing.
No divergence is added, and the equilibrium summand's own divergence — the dilated proxy recorded
by `MATH-R10-competitor-coefficient-convention` — is **removed** here. -/
theorem exists_publicGlobalVlasovSolution_physicalEquilibrium
    {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {C_W delta0 Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hCW : 0 < C_W)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfinL2 : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz (velocityDilate f0))
      ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d ((d : ℝ) + 1) Sf0 Sin
      (analyticMomentFamilyOfSchwartz (velocityDilate f0)) f_in)
    (GD : GevData d P Gf0 Gin (analyticMomentFamilyOfSchwartz (velocityDilate f0)) f_in)
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz (velocityDilate f0) 0)
      = analyticMomentFamilyOfSchwartz (velocityDilate f0) 0)
    (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      ∀ M : ℝ,
        (∀ T : ℝ, 0 ≤ T → ∀ eps : ℝ, 0 < eps →
          RegClassResidual P eps W ((d : ℝ) + 1) T M (S eps)) →
        ∃ H : GlobalEquationFamily P,
          H.kernel = W
            ∧ H.equilibrium = analyticMomentFamilyOfSchwartz (velocityDilate f0)
            ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                H.globalClassicalSolution 0 x v
                  = f0 v
                    + (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction (f_in 0) x v)
            ∧ (∀ t : ℝ, 0 < t → ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
                  HasFDerivAt (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
                      H.globalClassicalSolution p.1 p.2.1 p.2.2) L (t, x, v)
                    ∧ L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
                      + ∑ j : Fin d,
                          physicalField W (H.globalCoeff t) t x j
                            * L ((0 : ℝ), (0 : X d),
                                EuclideanSpace.single j (1 : ℝ)) = 0) := by
  obtain ⟨S, hS⟩ :=
    exists_publicGlobalVlasovSolution hd hs_lo hs_hi hlam2pos hlam21 hlam10 hM0 hm hP hCW
      W hW hWconj (velocityDilate f0) hfinL2 hmom hdelta0 MD GD hf0conj hinconj hNin
  refine ⟨S, fun M hres => ?_⟩
  obtain ⟨H, hker, heq0, htrace, hpde⟩ := hS M hres
  refine ⟨H, hker, heq0, fun x v => ?_, hpde⟩
  rw [htrace x v, equilibriumSummand_velocityDilate]

end

end Limit

end LandauDamping
