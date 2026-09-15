import LandauDamping.Book.PublicAssembly.Global
import LandauDamping.Book.PublicAssembly.GlobalUniqueness
import LandauDamping.Book.PublicAssembly.Clauses
import LandauDamping.Book.PublicAssembly.CompletionParameters
import LandauDamping.Gevrey.SourceSmallData
import LandauDamping.Limit.EpsilonLimit.GlobalFieldDamping
import LandauDamping.Limit.EpsilonLimit.GlobalFieldEverywhere
import LandauDamping.Limit.EpsilonLimit.GlobalScatBundle
import LandauDamping.Limit.EpsilonLimit.MeanZero
import LandauDamping.Limit.DatumRadius

/-!
# R11 Part C — `thm:MV`, all four clauses, one solution, one theorem

`Limit.thm_MV_public_global` is the deliverable of the R11 packet: a single theorem, at
the final completion moment floor, otherwise at `Limit.exists_publicGlobalVlasovSolution`'s
hypotheses and under its **one**
antecedent, whose conclusion conjoins all four clauses of `cleanLD.tex`'s `thm:MV` about one and
the same coefficient carrier `H`.

## The datum is quantified inside the conclusion, behind the constants

The binder list is `Limit.exists_publicGlobalVlasovSolution`'s minus the datum block
(`f^{in}`, its `MomentData`/`GevData` and the two datum pins), which now sits **inside** the
conclusion, after the existential that fixes `K_F`, `ε_*`, `C_G` and the scattering constant. That
preserves `thm:MV`'s uniformity in `h_in`: the constants precede the perturbation. Their current
dependence on higher equilibrium norms still needs reduction to the displayed analytic bounds
(`MATH-R12-equilibrium-constant-uniformity`). The datum order follows the
*constants uniform-by-type* rule
(`∃ C, ∀ x, …`, never `∀ x, ∃ C`). Nothing is asked that was not asked before: `∃ C, ∀ x, Φ`
implies `∀ x, ∃ C, Φ`, so this statement is strictly stronger than the one with the datum as a
binder.

## What had to change for this to be one theorem

`MATH-R10-comparator-carrier-gap`: the four clauses were proved at four different
`Classical.choose` witnesses. The repair is structural, not analytic — every constructor now has a
family-taking core (`Limit.exists_globalEquationFamily_of_family`,
`Limit.GlobalEquationFamily.gevreyFieldDamping_global`,
`Limit.GlobalEquationFamily.unique_against_unregClass_global`,
`Limit.GlobalEquationFamily.globalScatteringData`), and this theorem supplies all of them with the
family of `Limit.exists_uniform_fieldCoeff_bound_of_classes`, the one that also carries P14's
bundle.

## The antecedent list did not grow — it shrank

The R11 blueprint's GATE C asked whether to carry `Limit.thm_MV_public`'s three antecedents or
`Limit.exists_publicGlobalVlasovSolution`'s one. Neither was necessary in the end: the energy
input and the interval-integrability licence are theorems of the returned family's own
window-uniform Gevrey envelope, which is now exported, so **one** antecedent carries all four
clauses.

## The two vacuity guards

Two conjuncts exist only to keep a clause from being satisfiable by junk, and both were added at
the R11 audit:

* clause 2 additionally asserts that coefficient-level a.e. agreement forces the two **classical
  solutions** to be equal (`Limit.GlobalEquationFamily.globalClassicalSolution_eq_of_ae_eq`),
  which is what makes "unique `F`" a statement about `F`; the fixed-horizon
  `Limit.thm_MV_public` has carried the horizon version of this since R9.
* clause 4 additionally pins the scattering profile `g_∞` and the displayed difference into
  `e^{λ₂⟨∇⟩^s}L²`. Without that, `gevL2Norm`'s `ENNReal.toReal` junk value `0` makes the display
  true of an arbitrary `L²` profile with no Gevrey decay whatever.

## The two clause-local antecedents, and why they are not hypothesis growth

The field clause is guarded by `SourceSmallData` at the datum and a scale threshold, as `thm:MV`
guards it. The scattering clause is guarded by those and by `f^in(0,0,0) = 0` — the coefficient
reading of `thm:MV`'s own `∫ h_in = 0` (`MATH-MAIN-mean-zero`), which
`Limit/EpsilonLimit/GlobalDensityTail.lean` shows is not optional: without it the bundle field
`Limit.ScatteringData.rhoTail` is **false**. Both are source hypotheses, not repository licences,
and neither is a binder of this theorem.

R12 Packet B uses the source's polynomial-order-zero Gevrey budget at `P.lam1`.
`SourceSmallData.to_smallDataAt` absorbs the internal polynomial at `datumRadius P < P.lam1`.
The absorption factor is chosen before the datum, divides the threshold, and multiplies the
displayed constants. Neither `P.lam1` nor the scattering rate changes.

The remaining quantitative-equilibrium issue is separate: the chosen energy and scattering
constants use equilibrium moments through orders `m` and `m-1`, beyond the displayed order `M0`.
Schwartz regularity gives finiteness, not a uniform bound by those displayed lower-order norms.
This is the C/D constant gate, `MATH-R12-equilibrium-constant-uniformity`.

## Source

`cleanLD.tex` `thm:MV` (`:105-154`), all four clauses.

## Main theorems

* `Limit.publicTraceOrder`, `Limit.publicTraceOrder_spec` — the pointwise trace budget.
* `Limit.thm_MV_public_global`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier EnergyBootstrap FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- The pointwise trace budget used by `Limit.thm_MV_public_global`: the least integer above
`d/2`. -/
def publicTraceOrder (d : ℕ) : ℕ := d / 2 + 1

theorem publicTraceOrder_spec (d : ℕ) : d < 2 * publicTraceOrder d := by
  rw [publicTraceOrder]; omega

set_option maxHeartbeats 4000000 in
-- the conclusion conjoins six clauses over one carrier, so every `refine` slot re-elaborates a
-- large statement; the default budget is exceeded by the statement's size, not by any one step
/-- **R11 Part C — `thm:MV`, all four clauses, of one `F`, at `thm:MV`'s own binders.**

From the dimension `d ≥ 1`, the Gevrey exponent `s ∈ (1/3,1)`, the radii `λ₀ > λ₁ > λ₂ > 0`, the
moment orders `M₀ > d/2 + 1` and `m ≥ 3⌊d/2⌋ + 7`, a Coulomb/Newton potential `|Ŵ(k)| ≤ C_W|k|^{-2}`
with `Ŵ(−k) = conj Ŵ(k)`, and a Schwartz equilibrium meeting `thm:MV`'s displayed analytic moment
bound below R3's threshold — the internal existence theorem's hypotheses with the final completion
moment floor, and its **same** single antecedent, with the datum block quantified inside the
conclusion behind the
constants (see below) — there is one coefficient carrier `H` for which all four clauses of
`thm:MV` hold:

1. **existence** — `H.globalClassicalSolution` has the initial datum `f⁰ + h_in` and solves the
   physical Vlasov equation at every point of `(0,∞) × 𝕋^d × ℝ^d`;
2. **uniqueness** — it agrees almost everywhere, on every horizon and at every retained
   velocity-moment order, with any member of the advertised global class carrying the same
   equilibrium and the same datum at `t = 0`; and any *second* global carrier over the same
   equilibrium whose coefficients agree with `H`'s a.e. has the **same classical solution**, at
   every `t ≥ 0` and every `(x,v)` — so the clause is about the physical `F`, not only about an
   intermediate coefficient representative;
3. **Landau damping of the field** — `∑_{k≠0} e^{2λ₂⟨k,tk⟩^s}‖Ê(t,k)_j‖² ≤ K_F ε₀²` for every
   `t ≥ 0`;
4. **scattering** — at the source's own exponent,

       ∑_{|α| ≤ m−1} ‖e^{λ₂⟨∇⟩^s}(v^α(g(t) − g_∞))‖_{L²} ≤ C ε₀ e^{−((λ₁−λ₂)/10)⟨t⟩^s} ,

   with `g_∞` itself pinned into `e^{λ₂⟨∇⟩^s}L²` and the displayed
   difference pinned finite.

## The constants are chosen before the datum

`thm:MV` says `ε_*` and `C` depend "only on the preceding fixed parameters and on the displayed
analytic bounds for `f^0`" — i.e. they are chosen **before** `h_in` — and `AGENTS.md`'s
non-negotiable *constants uniform-by-type* rule says the same syntactically. So `K_F`, `ε_*`,
`C_G` and the scattering constant `C_scat` are existentially bound **first**, and the datum
`f^{in}` together with its `MomentData`/`GevData` bounds is quantified **after** them. Only the
class residual's own constant `M` — a repository licence, not a source object — is quantified
later still, which is why the scattering constant is a function of `M`.

## Why clause 4 carries two pins

`gevL2Norm λ₂ s` is `Real.sqrt ∘ ENNReal.toReal`, so it reads the **junk value `0`** wherever the
Gevrey functional is `⊤`. A clause that only bounded `∑ gevL2Norm λ₂ s (g(t) − g_∞)` would be
satisfied by any `L²` profile `g_∞` with no Gevrey decay at all, and would assert nothing. The two
conjuncts before the display — `g_∞` has finite Gevrey functional at the source's own `(λ₂,s)`,
with `‖g_∞‖ ≤ C_G ε₀`, and so does the displayed difference at every retained index and every
`t ≥ 0` — are what make the display a bound on an actual norm.

label: `thm:MV`

Faithfulness: **weaker** — the narrowed Gevrey range `s ∈ (1/3,1)` and the strengthened moment
order `m ≥ 3⌊d/2⌋ + 7` (locked decision 14); the coefficient-datum boundary (`f^in` is a
coefficient family, not a physical `h_in`); the class residual, asked at the returned family
inside the existential; the uniqueness clause as an implication whose antecedent is
`MATH-R9-limit-class-membership`; the scattering clause's carrier, which is the `ε`-limit's
pointwise
velocity moments on the retained pointwise range and its `L²`-selected moments above it
(`DEC-R11-scatteringdata-scope`); the scattering constant, which additionally depends on the
class residual's own licence constant `M` (its Duhamel factor is `retainedEnvelopeConst` at the
energy ceiling `max 0 M`), where the source's depends on the fixed parameters and `f^0` alone;
the scattering profile `g_∞`, which is bound after the smallness scale `ε₀` where the source binds
it before; and the energy/scattering constants' dependence on higher equilibrium moments than
the displayed order-`M0` analytic bounds (`MATH-R12-equilibrium-constant-uniformity`).
The smallness predicate now uses the source's bare Gevrey weight.
It also **inherits every disclosure of
`Limit.exists_publicGlobalVlasovSolution`**, in particular that clause 1 asserts differentiability
and the equation rather than the source's full classical-solution package — `ρ = ∫F dv` existing
and continuous, `n₀` constant (`MATH-MAIN-classical-reconstruction`,
`MATH-R8-velocity-integrability`) — and that clause 2's uniqueness class is `Limit.UnregClass`,
not the source's `C_tH^k_ℓ`, whose `k` and `ℓ` do not appear (`MATH-R10-physical-class-order`).
Every one of these is an already-recorded, separately-owned narrowing; **no hypothesis is added to
`Limit.exists_publicGlobalVlasovSolution`'s list, and no antecedent to its conclusion** — the
datum binders are moved *into* the conclusion, behind the constants' existential, which is a
strengthening. -/
theorem thm_MV_public_global {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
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
      ∀ (Nin Gf0 Gin : ℝ) (Sf0 Sin : ℕ → ℝ)
        (f_in : (Fin d → ℕ) → MixedCoeffField d d),
        MomentData d ((d : ℝ) + 1) Sf0 Sin (analyticMomentFamilyOfSchwartz f0) f_in →
        GevData d P Gf0 Gin (analyticMomentFamilyOfSchwartz f0) f_in →
        conjRefl (f_in 0) = f_in 0 →
        mixedL2Norm (f_in 0) ≤ Nin →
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
                    + (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction (f_in 0) x v)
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
                SourceSmallData P (fun alpha => mixedCoeffUncurry (f_in alpha)) eps0 →
                ∀ t : ℝ, 0 ≤ t → ∀ j : Fin d,
                  ∑' k : {k : LatticeVec d // k ≠ 0},
                      ENNReal.ofReal (Real.exp (2 * lam2
                          * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s)
                        * ‖bareFieldCoeff W (H.globalCoeff t) t k.1 j‖ ^ 2)
                    ≤ ENNReal.ofReal (KF * eps0 ^ 2))
            -- clause 4: `thm:MV`'s scattering display, at the source's own rate
            ∧ (∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
                SourceSmallData P (fun alpha => mixedCoeffUncurry (f_in alpha)) eps0 →
                f_in 0 0 0 = 0 →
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
  classical
  have hm : (d : ℝ) + 4 < (m : ℝ) := oldMomentBound_of_completion hmCompletion
  subst hP
  set Q : LDParameters d :=
    publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm with hQ
  -- the four parameter-side asks of the construction, all from R1's witnesses
  have hq : d < 2 * Nat.floor Q.m := publicLDParameters_d_lt_two_floor_m
  have hq0adm : s3Admissible Q ((d : ℝ) + 1) := publicLDParameters_s3Admissible
  have hN : ((d + 2 : ℕ) : ℝ) = ((d : ℝ) + 1) + 1 := by push_cast; ring
  have hW' : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + (1 : ℝ))) := by
    intro k hk
    have h := hW k hk
    norm_num at h ⊢
    exact h
  have hfloor : Nat.floor Q.m = m := by
    rw [hQ, publicLDParameters_m, Nat.floor_natCast]
  have hmnat : d + 4 < m := by exact_mod_cast hm
  set EC := publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi hlam2pos hlam21 hlam10
    hM0 hm W C_W delta0 f0 hfinL2 hmom hdelta0 with hEC
  -- the two `ε`-free, datum-free constants of P14's closure, at this equilibrium
  set KRhoVal : ℝ := Density.KRho d Q (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) with hKRhoVal
  set KEnerBase : ℝ := KEnerAt d Q
    (Background.Cstar Q.sigma C_W d (Nat.floor Q.m)
      (bgThetaZero Q (analyticMomentFamilyOfSchwartz f0)))
    (Cb1Of Q) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) with hKEnerBase
  have hKRho0 : (0 : ℝ) ≤ KRhoVal := by
    rw [hKRhoVal]
    exact le_trans zero_le_one (Density.one_le_KRho d Q _ _)
  have hKEnerBase0 : (0 : ℝ) ≤ KEnerBase := by
    rw [hKEnerBase]
    exact le_trans zero_le_one (one_le_KEnerAt d Q _ _
      (Background.Cstar_nonneg hCW.le (bgThetaZero_nonneg Q _)) (Cb1Of_nonneg Q))
  set KEnerVal : ℝ := ((multiIndexLeDeg d (Nat.floor Q.m)).card : ℝ) * KEnerBase with hKEnerVal
  have hKEner0 : (0 : ℝ) ≤ KEnerVal := by
    rw [hKEnerVal]
    exact mul_nonneg (Nat.cast_nonneg _) hKEnerBase0
  -- the scattering constant, as a function of the class licence `M` alone
  set CDuhOf : ℝ → ℝ := fun M => retainedEnvelopeConst d (m - 1)
    (retainedSobNorm (m - 1) 1 (analyticMomentFamilyOfSchwartz f0)) (max 0 M) with hCDuhOf
  have hCDuhOf0 : ∀ M : ℝ, (0 : ℝ) ≤ CDuhOf M := by
    intro M
    rw [hCDuhOf]
    exact retainedEnvelopeConst_nonneg d (m - 1)
      (retainedSobNorm_nonneg (m - 1) 1 _) (le_max_left 0 M)
  -- the equilibrium's fibre measurability, no longer routed through the datum's `MomentData`
  have hf0meas : ∀ beta : Fin d → ℕ,
      Measurable fun xi : EuclideanSpace ℝ (Fin d) =>
        analyticMomentFamilyOfSchwartz f0 beta 0 xi :=
    fun beta => measurable_analyticMomentFamilyOfSchwartz f0 beta 0
  -- `K_F` and `ε_*`, chosen before the datum
  obtain ⟨KF, epsStar, hKF0, hStar0, hfam⟩ :=
    exists_uniform_fieldCoeff_bound_of_classes Q hq publicLDParameters_a_lt_s
      publicLDParameters_a_lt_threshold hq0adm.q0Admissible.1 hCW le_rfl W hW' hWconj EC
      hf0conj hf0meas
  set absorb : ℝ := sharpAbsorbConst Q (datumRadius Q) with habsorb
  have habsorbPos : 0 < absorb :=
    sharpAbsorbConst_pos Q (datumRadius_nonneg Q) (datumRadius_lt_lam1 Q)
  refine ⟨KF * absorb ^ 2, epsStar / absorb, (2 * KEnerVal) * absorb,
    fun M => publicScatConst d Q C_W KRhoVal KEnerVal (CDuhOf M) (m - 1) * absorb,
    mul_nonneg hKF0 (sq_nonneg _), div_pos hStar0 habsorbPos,
    mul_nonneg (by linarith) habsorbPos.le, fun M => mul_nonneg
      (publicScatConst_nonneg Q (m - 1) hCW hKRho0 hKEner0 (hCDuhOf0 M)) habsorbPos.le, ?_⟩
  intro Nin Gf0 Gin Sf0 Sin f_in MD GD hinconj hNin
  -- the master family: the `ε`-uniform field bound, the Gevrey window, and P14's budgets
  obtain ⟨S, hSf0, hSinit, hSareg, hSvel, hSconj, hSgev, hSbudget, hbound⟩ :=
    hfam Nin Gf0 Gin (datumRadius Q) Sf0 Sin f_in
      (initialClassAt_datumRadius_of_classes MD GD) MD GD hinconj hNin
  refine ⟨S, fun M hres => ?_⟩
  -- the global carrier, built from that very family
  obtain ⟨H, hHW, hHq0, hHT, hHM, hHCW, hHgamma, hHN, hHf0, hHinit, hHS⟩ :=
    exists_globalEquationFamily_of_family Q hq hq0adm hN hCW le_rfl W hW' hWconj EC
      S hSf0 hSinit hSareg hSvel hSgev hSconj M hres
  have hker : H.kernel = W := by rw [← H.kernel_eq 0]; exact hHW 0
  have hpot : H.potentialConst = C_W := by rw [← H.potentialConst_eq 0]; exact hHCW 0
  have heq0 : H.equilibrium = analyticMomentFamilyOfSchwartz f0 := by
    rw [← H.equilibrium_eq 0]; exact hHf0 0
  refine ⟨H, hker, heq0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- clause 1a
    intro x v
    have hinit : ∀ eps ∈ Set.Ioc (0 : ℝ) 1,
        ((H.horizon 1).toEpsilonLimitSetup.S eps).a 0 0 = f_in 0 :=
      fun eps heps => hHinit 1 eps heps.1 0
    rw [H.globalClassicalSolution_zero zero_lt_one hinit x v, heq0]
  · -- clause 1b
    intro t ht x v
    obtain ⟨L, hL, hvl⟩ := H.globalClassicalSolution_vlasov hq le_rfl ht x v
    exact ⟨L, hL, by rwa [hker] at hvl⟩
  · -- clause 2
    intro n M' U' CU' hf0eq h0
    have hqTrace : d < 2 * momentTraceOrder d := lt_two_mul_momentTraceOrder d
    have hnTrace : (d : ℝ) / 2 < (momentTraceOrder d : ℝ) := by
      have hcast : (d : ℝ) < 2 * (momentTraceOrder d : ℝ) := by exact_mod_cast hqTrace
      linarith
    have hmFloor : d + 4 ≤ Nat.floor Q.m := by rw [hfloor]; omega
    have hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ momentTraceOrder d + 1 →
        ∀ zeta : EuclideanSpace ℝ (Fin d),
          ‖analyticMomentFamilyOfSchwartz f0 gam 0 zeta‖
            ≤ schwartzMomentSupConst (momentTraceOrder d + 1) f0 := by
      intro gam hgam zeta
      rw [← hHf0 0]
      exact (H.horizon 0).toEpsilonLimitSetup.norm_f0_le_of_schwartz
        (momentTraceOrder d + 1) f0 (hHf0 0) gam hgam zeta
    have hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < momentTraceOrder d + 1 →
        ∀ (i : Fin d) (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
          HasDerivAt (fun r : ℝ => analyticMomentFamilyOfSchwartz f0 gam mm
              (xi + r • EuclideanSpace.single i (1 : ℝ)))
            (Complex.I * analyticMomentFamilyOfSchwartz f0 (gam + Pi.single i 1) mm
              (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau := by
      intro gam hgam i mm xi tau
      rw [← hHf0 0]
      exact (H.horizon 0).toEpsilonLimitSetup.hasDerivAt_f0_line_of_schwartz f0 (hHf0 0)
        gam i mm xi tau
    exact H.unique_against_unregClass_global hHW hHT hHf0 hqTrace hnTrace
      (by
        have hbud := momentTraceOrder_double_add_two_le hmFloor
        omega)
      (momentTraceOrder_double_add_two_le hmFloor)
      hf0bd hf0line n U' CU' hf0eq h0
  · -- clause 2b: coefficient-level a.e. agreement is equality of the physical solutions
    intro H' hf0eq hae t ht x v
    exact H.globalClassicalSolution_eq_of_ae_eq H' hq le_rfl hf0eq hae ht x v
  · -- clause 3
    intro epsSource hepsSource hthrSource hsource
    let eps0 : ℝ := absorb * epsSource
    have heps0 : 0 < eps0 := mul_pos habsorbPos hepsSource
    have hthr : eps0 ≤ epsStar := by
      simpa only [eps0, mul_comm] using (le_div_iff₀ habsorbPos).mp hthrSource
    have hsmall : SmallDataAt Q (datumRadius Q)
        (fun alpha => mixedCoeffUncurry (f_in alpha)) eps0 :=
      hsource.to_smallDataAt (datumRadius_nonneg Q) (datumRadius_lt_lam1 Q)
    have he1pos : 0 < Density.eps1 Q (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 :=
      EC.density_eps1_pos hCW.le
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ j : Fin d,
        ∑' k : {k : LatticeVec d // k ≠ 0}, fieldDampingTerm H t j k
          ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
      simpa only [fieldDampingTerm, hker] using
        H.gevreyFieldDamping_global hq le_rfl hHW hHT hHS
          he1pos (eps1_le_one Q _ _ _ _)
          (fun eps heps he1 heL => hbound eps heps he1 heL eps0 heps0 hthr hsmall)
    have hall := H.fieldDamping_everywhere_of_ae hq le_rfl hae
    have hscale : KF * eps0 ^ 2 = (KF * absorb ^ 2) * epsSource ^ 2 := by
      dsimp only [eps0]
      ring
    simpa only [fieldDampingTerm, hker, hscale, hQ, publicLDParameters_lam2,
      publicLDParameters_s] using hall
  · -- clause 4
    intro epsSource hepsSource hthrSource hsource hmean
    let eps0 : ℝ := absorb * epsSource
    have heps0 : 0 < eps0 := mul_pos habsorbPos hepsSource
    have hthr : eps0 ≤ epsStar := by
      simpa only [eps0, mul_comm] using (le_div_iff₀ habsorbPos).mp hthrSource
    have hsmall : SmallDataAt Q (datumRadius Q)
        (fun alpha => mixedCoeffUncurry (f_in alpha)) eps0 :=
      hsource.to_smallDataAt (datumRadius_nonneg Q) (datumRadius_lt_lam1 Q)
    -- the window sequence, entirely inside the regularization window
    set e1 : ℝ := Density.eps1 Q (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 with he1def
    have he1pos : 0 < e1 := EC.density_eps1_pos hCW.le
    set epsMax : ℝ := min 1 e1 with hepsMaxDef
    have hepsMaxPos : 0 < epsMax := lt_min zero_lt_one he1pos
    set e : ℕ → ℝ := fun n => epsMax / ((n : ℝ) + 1) with hedef
    have hepos : ∀ n, 0 < e n := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact div_pos hepsMaxPos hn
    have heMax : ∀ n, e n ≤ epsMax := fun n => windowSeq_le hepsMaxPos n
    have hele1 : ∀ n, e n ≤ 1 := fun n => (heMax n).trans (min_le_left _ _)
    have hewin : ∀ n, e n ≤ e1 := fun n => (heMax n).trans (min_le_right _ _)
    have hetend : Tendsto e atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
      tendsto_windowSeq hepsMaxPos
    -- the analytic class at every horizon and scale, from the single antecedent
    have hCfam : ∀ T : ℝ, 0 ≤ T → ∀ eps : ℝ, 0 < eps →
        RegClass Q eps W ((d : ℝ) + 1) T M C_W 1 (d + 2) (S eps) := by
      intro T hT eps heps
      have hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
          ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)) :=
        fun t _ k => hSareg eps heps t k
      have R := hres T hT eps heps
      exact regClass_of_globalData Q heps hq hq0adm.q0Admissible hN hCW le_rfl hW' hWconj
        (fun t _ => hSvel eps heps t) hareg
        (s3RegX_low_of_regClassResidual Q R hareg)
        (s3RegX_mid_of_regClassResidual Q hq0adm R hareg) R
    have henerD : ∀ eps : ℝ, 0 < eps → ∀ tau : ℝ, 0 ≤ tau →
        enerFun Q (fun s alpha => mixedCoeffUncurry ((S eps).a s alpha)) tau ≤ M :=
      fun eps heps tau htau => (hCfam tau htau eps heps).hener tau ⟨htau, le_rfl⟩
    have hM0 : (0 : ℝ) ≤ M :=
      le_trans (enerFun_nonneg Q _ 0) (henerD 1 one_pos 0 le_rfl)
    -- the `ε`-free energy budget, at the datum's own smallness scale
    set BEe : ℝ := 2 * KEnerBase * eps0 with hBEeDef
    have hBEe0 : (0 : ℝ) ≤ BEe := by rw [hBEeDef]; positivity
    have hKE : ((multiIndexLeDeg d (Nat.floor Q.m)).card : ℝ) * BEe ≤ 2 * KEnerVal * eps0 := by
      rw [hBEeDef, hKEnerVal]; ring_nf; exact le_rfl
    -- the class bound, inflated to a nonnegative value so `C_Duh` can be chosen before `hres`
    have hMplus0 : (0 : ℝ) ≤ max 0 M := le_max_left 0 M
    have henerDplus : ∀ eps : ℝ, 0 < eps → ∀ tau : ℝ, 0 ≤ tau →
        enerFun Q (fun s alpha => mixedCoeffUncurry ((S eps).a s alpha)) tau ≤ max 0 M :=
      fun eps heps tau htau => (henerD eps heps tau htau).trans (le_max_right 0 M)
    -- the `ε₀`-scaled energy budget, on the window
    have henerE : ∀ tau : ℝ, 0 ≤ tau → ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        enerFun Q (fun s alpha => mixedCoeffUncurry ((S eps).a s alpha)) tau ≤ BEe := by
      intro tau htau
      filter_upwards [Ioc_mem_nhdsGT hepsMaxPos] with eps hw
      obtain ⟨-, -, hb⟩ := hSbudget eps hw.1 (hw.2.trans (min_le_left _ _))
        (hw.2.trans (min_le_right _ _))
      refine enerFun_le_of_Ener_eps_le Q _ ?_ ((hb eps0 heps0 hthr hsmall tau htau).2)
        ⟨htau, le_rfl⟩
      refine ⟨M, ?_⟩
      rintro y ⟨t', ht', rfl⟩
      exact (hCfam tau htau eps hw.1).hener t' ht'
    -- the three density licences, at the window sequence
    have hmeasS : ∀ (n : ℕ) (k : LatticeVec d),
        Measurable fun t => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k :=
      fun n k => (hSbudget (e n) (hepos n) (hele1 n) (hewin n)).1 k
    have hfinS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
        (∫⁻ t in Set.Ioc (0 : ℝ) T,
          rhoIntegrand Q (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) t)
          ≠ ⊤ :=
      fun n T hT => (hSbudget (e n) (hepos n) (hele1 n) (hewin n)).2.1 T hT
    have hboundS : ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
        Rho_eps Q (fun t k => FieldTrace.densityTrace (e n) ((S (e n)).a t 0) t k) T
          ≤ 2 * KRhoVal * eps0 :=
      fun n T hT =>
        ((hSbudget (e n) (hepos n) (hele1 n) (hewin n)).2.2 eps0 heps0 hthr hsmall T hT).1
    -- `thm:MV`'s mean-zero hypothesis, at the carrier
    have hzero : ∀ tau : ℝ, 0 ≤ tau → bareTrace (H.globalCoeff tau) tau 0 = 0 := by
      intro tau htau
      have htn : tau ∈ Set.Icc (0 : ℝ) (H.horizon (Nat.ceil tau + 1)).toEpsilonLimitSetup.T :=
        H.mem_Icc_horizonCeil htau
      have hpin : ∀ eps : ℝ, 0 < eps →
          ((H.horizon (Nat.ceil tau + 1)).toEpsilonLimitSetup.S eps).a 0 0 = f_in 0 :=
        fun eps heps => hHinit (Nat.ceil tau + 1) eps heps 0
      have hz := (H.horizon (Nat.ceil tau + 1)).limitCoeffRep_totalMass_eq_zero_of_datum
        hpin hmean htn
      rw [bareTrace, H.globalCoeff_eq_limitCoeffRep hq le_rfl (Nat.ceil tau + 1) htau htn]
      have hlat0 : latticeToEuclidean (0 : LatticeVec d) = (0 : EuclideanSpace ℝ (Fin d)) := by
        ext i
        simp [latticeToEuclidean]
      have hsm0 : (tau : ℝ) • latticeToEuclidean (0 : LatticeVec d)
          = (0 : EuclideanSpace ℝ (Fin d)) := by rw [hlat0, smul_zero]
      rw [hsm0]
      exact hz
    -- the bundle, and `prop:P15-scattering` at it
    obtain ⟨SD, hSDf, hSDdt, hSDdamping⟩ := H.globalScatteringData (q := publicTraceOrder d)
      (mrange := d / 2 + 2)
      (Nscat := m - 1)
      (publicTraceOrder_spec d)
      (by rw [hfloor, publicTraceOrder]; omega)
      (by rw [hfloor, publicTraceOrder]; omega)
      (by rw [hfloor]; omega)
      (by
        rw [hfloor, publicTraceOrder]
        exact completionMomentBudget hmCompletion)
      (by
        rw [hfloor]
        exact completionScatteringRange hmCompletion)
      hW' hCW le_rfl hker hpot hM0 hHT hHS hHM hSareg hSvel hSgev
      hBEe0 hMplus0 hKRho0 hKEner0 heps0.le henerE henerDplus hKE
      e hepos hele1 hetend hmeasS hfinS hboundS hzero
    -- the bundle's Duhamel constant is `CDuhOf M`, once the equilibrium is named
    have hCD : retainedEnvelopeConst d (m - 1)
        (retainedSobNorm (m - 1) 1 H.equilibrium) (max 0 M) = CDuhOf M := by
      simp only [hCDuhOf, heq0]
    obtain ⟨finf, hmemInf, hpin, hfindiff, hmain⟩ :=
      public_scattering_rate_at hd hs_lo hs_hi hlam2pos hlam21 hm rfl SD
    have hscaleG : 2 * KEnerVal * eps0 = (2 * KEnerVal * absorb) * epsSource := by
      dsimp only [eps0]
      ring
    refine ⟨finf, hmemInf, fun alpha halpha =>
      ⟨(hpin alpha halpha).1, by simpa only [hscaleG] using (hpin alpha halpha).2⟩,
      fun t ht alpha halpha => ?_, fun t ht => ?_⟩
    · have h := hfindiff t ht alpha halpha
      rwa [hSDf] at h
    · have h := hmain t ht
      rw [hSDf, hCD] at h
      convert h using 1 <;> dsimp only [eps0] <;> ring

end

end Limit

end LandauDamping
