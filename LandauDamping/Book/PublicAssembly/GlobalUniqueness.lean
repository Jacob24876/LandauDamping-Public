import LandauDamping.Book.PublicAssembly.Uniqueness
import LandauDamping.Limit.EpsilonLimit.GlobalAssembly

/-!
# R11 Part C — `thm:MV`'s uniqueness clause at the **global** coefficient carrier

`Limit.EpsilonLimitEquationSetup.unique_against_unregClass` compares one horizon's `ε`-limit with
an arbitrary member of the advertised global class on that horizon.  `thm:MV` asks the comparison
on `[0,∞)`.

The transport is one rewrite.  `Limit.GlobalEquationFamily.globalMomentRep` **is** every horizon's
`limitMomentRep` at every nonnegative time
(`Limit.GlobalEquationFamily.globalMomentRep_eq_horizon`), so the fixed-horizon conclusion, read at
the horizon `m`, is literally the global conclusion on `[0, m+1]`.  Quantifying `m` over `ℕ` covers
`[0,∞)`, since `⋃ m [0, m+1] = [0,∞)`.

## What is *not* transported

The hypothesis `CU'`, the comparator's `Limit.UnregClass` membership, is asked at the horizon
`m + 1` — the comparator has to be in the class on the interval the conclusion is drawn on.  That
is the source's own shape (`thm:MV` asks the competitor to be a solution in the advertised class
on `[0,T)` for every `T`) and is not a repository narrowing.

The clause remains an **implication** whose antecedent — coefficient-level agreement of the two
data at `t = 0` — is `MATH-R9-limit-class-membership`, exactly as in the landed
`Limit.thm_MV_public`.  Nothing about that changes here.

## Interval and regime

Each integer horizon `[0, m+1]`, hence `[0,∞)`; the retained comparison range `|α| ≤ n` with
`d/2 < n`, `n ≤ ⌊m⌋` and `n + 2 + q ≤ ⌊m⌋`.

## Source

`cleanLD.tex` `thm:MV` (`:105-154`), uniqueness clause.

## Main theorems

* `Limit.GlobalEquationFamily.unique_against_unregClass_global`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ENNReal

noncomputable section

variable {d : ℕ}

/-- **`thm:MV`'s uniqueness clause at the global carrier, on every integer horizon.**

The global coefficient family agrees almost everywhere, at every retained velocity-moment order
and at every time of `[0, m+1]`, with any member `U'` of the advertised global class on that
horizon which carries the same equilibrium and the same datum at `t = 0`.

Since every `t ≥ 0` lies in some `[0, m+1]`, this is `thm:MV`'s uniqueness clause on `[0,∞)` for
a comparator that is in the class on every horizon.

Interval and regime: `t ∈ [0, m+1]` for each `m : ℕ`; `|α| ≤ n` with `d < 2q`, `d/2 < n`,
`n ≤ ⌊m⌋` and `n + 2 + q ≤ ⌊m⌋`.

Faithfulness: **weaker** — uniqueness is an implication whose antecedent, coefficient-level
agreement of the two families at `t = 0`, is `MATH-R9-limit-class-membership` and is not
discharged here. (Unchanged from the landed fixed-horizon clause; the horizon restriction of
`Limit.thm_MV_public` is **removed**.) -/
theorem GlobalEquationFamily.unique_against_unregClass_global {P : LDParameters d}
    (H : GlobalEquationFamily P) {q0 M C_W gamma : ℝ} {N n q : ℕ}
    {W : LatticeVec d → ℂ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hHW : ∀ m : ℕ, (H.horizon m).toEpsilonLimitSetup.W = W)
    (hHT : ∀ m : ℕ, (H.horizon m).toEpsilonLimitSetup.T = (m : ℝ) + 1)
    (hHf0 : ∀ m : ℕ, (H.horizon m).toEpsilonLimitSetup.f0 = f0)
    (hq : d < 2 * q) (hn : (d : ℝ) / 2 < (n : ℝ))
    (hnP : n ≤ Nat.floor P.m) (hbudget : n + 2 + q ≤ Nat.floor P.m)
    {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ n + 1 →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < n + 1 → ∀ (i : Fin d)
      (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => f0 gam mm (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    (m : ℕ) (U' : UnregProfileSolution P W)
    (CU' : UnregClass P W q0 ((m : ℝ) + 1) M C_W gamma N U')
    (hf0' : f0 = U'.f0)
    (h0 : ∀ alpha ∈ multiIndexLeDeg d n, H.globalMomentRep alpha 0 = U'.a 0 alpha) :
    ∀ t ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1), ∀ alpha ∈ multiIndexLeDeg d n,
      mixedCoeffUncurry (H.globalMomentRep alpha t)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (U'.a t alpha) := by
  have hT0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h0' : ∀ alpha ∈ multiIndexLeDeg d n,
      (H.horizon m).toEpsilonLimitSetup.limitMomentRep alpha 0 = U'.a 0 alpha := by
    intro alpha ha
    rw [← H.globalMomentRep_eq_horizon alpha le_rfl m]
    exact h0 alpha ha
  have hkey := (H.horizon m).unique_against_unregClass U' CU' (hHW m) (hHT m)
    ((hHf0 m).trans hf0') hq hn hnP hbudget hT0 (H.hconj m)
    (Cf0 := Cf0)
    (by intro gam hgam zeta; rw [hHf0 m]; exact hf0bd gam hgam zeta)
    (by
      intro gam hgam i mm xi tau
      rw [hHf0 m]
      exact hf0line gam hgam i mm xi tau) h0'
  intro t ht alpha ha
  rw [H.globalMomentRep_eq_horizon alpha ht.1 m]
  exact hkey t ht alpha ha

end

end Limit

end LandauDamping
