import LandauDamping.Book.PublicAssembly.Existence
import LandauDamping.Limit.EpsilonLimit.UniformField.Display
import LandauDamping.Limit.DatumRadius

/-!
# R10 Stage 1c — three of `thm:MV`'s clauses at **one** `F`, at `thm:MV`'s own binders

`Book/PublicAssembly/Existence.lean` proves the existence and initial-datum clauses at the public
binders; `Book/PublicAssembly/Clauses.lean` proves the field display, but at the `ε`-**regularized**
solution at a fixed `ε > 0`, which is a different object. That split is
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b), and
`Limit/EpsilonLimit/UniformField/` closes it: the field display now holds at the `ε → 0` limit of a
scale family that also carries the bundle, hence at an `EpsilonLimitEquationSetup`.

This module reads that at R1's public parameters. The result is a single
`D : Limit.EpsilonLimitEquationSetup` whose classical solution has

* the initial datum `F(0,x,v) = f⁰(v) + h_{in}(x,v)`,
* the physical Vlasov equation at **every** point of `(0,T) × 𝕋^d × ℝ^d`, and
* `thm:MV`'s Landau-damping display for **its own** electric field,

all three of one `F`. `thm:MV`'s fourth clause, the scattering rate, is carrier (c) and is **not**
here: `Limit.ScatteringData` is still unconstructed at the limit family
(`MATH-R6-scatteringdata-unconstructed`), so `Limit.thm_MV_public` still cannot conjoin all four.

## The field is the equation's own field

The display is written at `Limit.bareFieldCoeff W (D.limitCoeffRep t)`, and the Vlasov clause's
field is `Limit.physicalField W (D.limitCoeffRep t) t x j`, which is by definition
`∑_k bareFieldCoeff W (D.limitCoeffRep t) t k j · e^{ik·x}`. So the bounded object is the Fourier
side of the very field the equation is written with — not a comparably-named one.

## What is carried, and how it compares with `Limit.exists_publicVlasovSolution`

**Exactly** what that theorem carries — nothing more, since 2026-09-11.

The `IC : Limit.InitialClass` binder that stood here is now **discharged, not carried**: R11
Part A generalized the datum class over its Gevrey radius and proved
`Limit.initialClass_of_momentGev`, which builds `Limit.InitialClassAt P lam' f_in` from the
`MomentData`/`GevData` this theorem already carries at any `lam' < λ₁`. The instance used is
`Limit.initialClassAt_datumRadius_of_classes MD GD`, at `lam' = Limit.datumRadius P`. That closes
the licence `DEC-R10-fielddamping-sibling-not-headline` records, and it is what makes the field
clause foldable into the public headline with **no** hypothesis growth.

Two further items stood here until 2026-09-10 and are also **discharged, not carried**.

* `hf0meas`, the equilibrium's fibrewise moment measurability at every order, is
  `fun β => (MD.hf0contAll β 0).measurable`: `Limit.MomentData` carries `hf0vel` and `hf0sm`,
  whose composite is continuity of every moment fibre at every order. (This does *not* close
  `MATH-P22-equilibrium-fibre-measurability`, which asks for the same fact from
  `Limit.EquilibriumClass` alone; it observes that at these binders `MomentData` is present.)
* `hGmeas` and `hintPair`, the two scale-dependent analytic licences of
  `DEC-P23-headline-licences`, were **dead binders**: the proof of
  `Limit.exists_epsilonLimitSetup_fieldDamping_of_classes` introduced and never used them,
  because `Limit.globalData_of_solution_of_classes` derives both internally from
  `Limit.measurable_forcingGQ_forward_of_solution` and
  `Limit.integrable_energyPairing_of_forcingGQ`. Deleting them cost nothing but a build.

The regularization window is nonempty by the equilibrium positivity theorem, without a
separate hypothesis on the public input.

`hres` is asked exactly as `Limit.exists_publicVlasovSolution` asks it. **`henergy` and `hrhs` are
no longer asked at all (R11 Part C)**: both are theorems of the returned family's own
window-uniform Gevrey envelope, which `Limit.exists_uniform_fieldCoeff_bound_of_classes` now
exports — see `Limit/EpsilonLimit/UniformField/Display.lean`. The antecedent list inside the
existential is therefore `Limit.exists_publicGlobalVlasovSolution`'s, which is what lets the field
clause be conjoined to the public global headline with no antecedent growth.

**This theorem is a sibling of `Limit.thm_MV_public`, not a replacement, and the two `D`s are
different terms** — but since the `IC` discharge above it is no longer a *stronger-hypothesis*
sibling, and R11 Part C folds its clause into `Limit.thm_MV_public_global` at
`Limit.exists_publicGlobalVlasovSolution`'s hypotheses unchanged.

⚠ **Quantifier order.** This theorem, like every fixed-horizon member of the chain, binds `K_F`
and `ε_*` existentially in its *conclusion*, i.e. after the datum binder `f_in`. `thm:MV` chooses
them from the fixed parameters and the analytic bounds for `f^0` alone — before `h_in` — and
`AGENTS.md`'s *constants uniform-by-type* rule says the same. `Limit.thm_MV_public_global` has the
source's order; the residual here is
`_formalization/deferrals.yaml#DEC-R11-fieldclause-constant-order`.

## Interval and regime

`d ≥ 1`; `1/3 < s < 1`; `0 < λ₂ < λ₁ < λ₀`; `M₀ > d/2 + 1`; `m > d + 4`; `C_W > 0` at the
Coulomb/Newton decay; a single horizon `T ≥ 0`. The PDE holds on the **open** `(0,T)`; the field
display at every `T > 0`, every `ε₀ ∈ (0, ε_*]` with `SmallData`, almost every `t ∈ (0,T]` and
every component `j`.

## Source

`cleanLD.tex` `thm:MV` (`:105-154`), existence, initial-datum and field clauses.

## Main declarations

* `Limit.publicEps1`
* `Limit.exists_publicVlasovSolution_fieldDamping`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate ENNReal

noncomputable section

variable {d : ℕ}

/-- **The sufficient regularization threshold at R1's public equilibrium.**

`Density.eps1 = min 1 (1+2(1+C_res)C^♭_def)⁻¹`, read at the equilibrium
`Limit.publicEquilibriumClass` builds from a Schwartz `f⁰`. -/
noncomputable def publicEps1 (d : ℕ) (s lam0 lam1 lam2 : ℝ) (M0 m : ℕ)
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) (hm : (d : ℝ) + 4 < (m : ℝ))
    (W : LatticeVec d → ℂ) (C_W delta0 : ℝ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfinL2 : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W) : ℝ :=
  let EC := publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi hlam2pos hlam21 hlam10
    hM0 hm W C_W delta0 f0 hfinL2 hmom hdelta0
  Density.eps1 (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0

set_option maxHeartbeats 1000000 in
-- The conclusion carries a scale family, five licence blocks, an `EpsilonLimitEquationSetup` and
-- four clauses about it; the default 200000 heartbeats is spent inside the licence blocks.
/-- **R10 Stage 1c — existence, initial datum and Landau damping of one `F`, at `thm:MV`'s own
binders.**

From the dimension `d ≥ 1`, the Gevrey exponent `s ∈ (1/3,1)`, the radii `λ₀ > λ₁ > λ₂ > 0`, the
moment orders `M₀ > d/2 + 1` and `m > d + 4`, a Coulomb/Newton potential `|Ŵ(k)| ≤ C_W|k|^{-2}`
with `Ŵ(−k) = conj Ŵ(k)`, and a Schwartz equilibrium `f⁰` meeting `thm:MV`'s displayed analytic
moment bound below R3's threshold — together with the datum bundles and the licences listed in the
module docstring — there is a coefficient family `F` on `𝕋^d × ℝ^d` which

* has the initial datum `F(0,x,v) = f⁰(v) + h_{in}(x,v)`;
* solves the physical Vlasov equation at **every** point of `(0,T) × 𝕋^d × ℝ^d`, with `E_F` the
  field of `F`'s own density; and
* obeys `thm:MV`'s Landau-damping display for that same `E_F`,

      ∑_{k ≠ 0} e^{2λ₂⟨k, tk⟩^s}·‖Ê_F(t,k)_j‖² ≤ K_F·ε₀² ,

with `K_F` and `ε_*` bound before the regularization scale, hence genuinely uniform.

This is what `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b) asks for:
the field display is no longer at a fixed-`ε` regularized solution, but at this theorem's own `F`.
Carrier (c) — the scattering rate — is untouched and remains the reason `Limit.thm_MV_public`
cannot yet conjoin all four clauses.

Faithfulness: **weaker** — a single horizon `T` rather than `thm:MV`'s "for every `T > 0`", the
narrowed exponent range `s ∈ (1/3,1)` and the strengthened moment order `m > d + 4` (locked
decisions 11 and 13), the field display for almost every `t ∈ (0,T]` where the source states every
`t` (the null set is the constructed solution's Volterra identity), and the licences of the module
docstring. The `Limit.InitialClass` licence is **no longer among them**: it is discharged by
`Limit.initialClassAt_datumRadius_of_classes`. -/
theorem exists_publicVlasovSolution_fieldDamping {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {C_W delta0 T Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hCW : 0 < C_W) (hT0 : 0 ≤ T)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfinL2 : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d ((d : ℝ) + 1) Sf0 Sin (analyticMomentFamilyOfSchwartz f0) f_in)
    (GD : GevData d P Gf0 Gin (analyticMomentFamilyOfSchwartz f0) f_in)
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz f0 0)
      = analyticMomentFamilyOfSchwartz f0 0)
    (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ (S : ∀ eps : ℝ, RegProfileSolution P eps W) (KF epsStar : ℝ),
      0 ≤ KF ∧ 0 < epsStar
        ∧ ∀ M : ℝ,
            (∀ eps : ℝ, 0 < eps → RegClassResidual P eps W ((d : ℝ) + 1) T M (S eps)) →
            ∃ D : EpsilonLimitEquationSetup P,
              D.toEpsilonLimitSetup.W = W
                ∧ D.toEpsilonLimitSetup.T = T
                -- the initial datum, `F(0) = f⁰ + h_in`
                ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                    D.classicalSolution 0 x v
                      = (fourierModeNormalization d : ℂ)⁻¹
                          * profileReconstruction (analyticMomentFamilyOfSchwartz f0 0) (0 : X d) v
                        + (fourierModeNormalization d : ℂ)⁻¹
                          * profileReconstruction (f_in 0) x v)
                -- the everywhere physical Vlasov equation
                ∧ (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                    ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
                      HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
                          D.classicalSolution q.1 q.2.1 q.2.2) L (t, x, v)
                        ∧ L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
                          + ∑ j : Fin d,
                              physicalField W (D.toEpsilonLimitSetup.limitCoeffRep t) t x j
                                * L ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0)
                -- `thm:MV`'s Landau-damping display, for that same field
                ∧ ∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
                    SmallData P (fun α => mixedCoeffUncurry (f_in α)) eps0 → 0 < T →
                    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
                      t ∈ Set.Icc (0 : ℝ) T → ∀ j : Fin d,
                        ∑' k : {k : LatticeVec d // k ≠ 0},
                            ENNReal.ofReal (Real.exp (2 * lam2
                                * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                              * ‖bareFieldCoeff W
                                  (D.toEpsilonLimitSetup.limitCoeffRep t) t k.1 j‖ ^ 2)
                          ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  subst hP
  -- the four parameter-side asks of the construction, all from R1's witnesses
  have hq : d < 2 * Nat.floor
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m :=
    publicLDParameters_d_lt_two_floor_m
  have hq0 : s3Admissible
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm) ((d : ℝ) + 1) :=
    publicLDParameters_s3Admissible
  have hN : ((d + 2 : ℕ) : ℝ) = ((d : ℝ) + 1) + 1 := by push_cast; ring
  have hW' : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + (1 : ℝ))) := by
    intro k hk
    have h := hW k hk
    norm_num at h ⊢
    exact h
  -- R3's equilibrium bridge: `EquilibriumClass` is constructed, not assumed. It is written out
  -- rather than named, so that `Limit.publicEps1` unfolds against it definitionally.
  obtain ⟨S, KF, epsStar, hKF0, hStar0, hSf0, hSinit, _hSgev, hmain⟩ :=
    exists_epsilonLimitSetup_fieldDamping_of_classes
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm) hq
      publicLDParameters_a_lt_s publicLDParameters_a_lt_threshold hq0 (N := d + 2) hN hCW
      le_rfl hT0 W hW' hWconj
      (publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi hlam2pos hlam21 hlam10
        hM0 hm W C_W delta0 f0 hfinL2 hmom hdelta0)
      (initialClassAt_datumRadius_of_classes MD GD) MD GD hf0conj hinconj hNin
      (fun beta => (MD.hf0contAll beta 0).measurable)
  refine ⟨S, KF, epsStar, hKF0, hStar0, ?_⟩
  intro M hres
  obtain ⟨D, hDW, hDT, hDSf0, hDinit, -, hfield⟩ := hmain M hres
  have hDf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz f0 := hDSf0 0
  refine ⟨D, hDW, hDT, fun x v => ?_, fun t ht x v => ?_, ?_⟩
  · have hinit : ∀ eps : ℝ, 0 < eps → (D.toEpsilonLimitSetup.S eps).a 0 0 = f_in 0 :=
      fun eps heps => hDinit eps heps 0
    rw [classicalSolution_zero_of_regInit D hinit x v, hDf0]
  · have htD : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T := by rw [hDT]; exact ht
    refine ⟨D.classicalSolutionFDeriv (t, x, v),
      D.hasFDerivAt_classicalSolution (p := (t, x, v)) htD, ?_⟩
    have hv := D.vlasov_everywhere htD x v
      (D.hasFDerivAt_classicalSolution (p := (t, x, v)) htD)
    rw [← hDW]
    exact hv
  · intro eps0 heps0 hthreshold hsmall hT
    exact hfield eps0 heps0 hthreshold
      (smallDataAt_of_smallData _ (datumRadius_lt_lam1 _).le hsmall) hT

end

end Limit

end LandauDamping
