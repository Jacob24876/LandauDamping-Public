import LandauDamping.Limit.EpsilonLimit.HkmClass.Naming
import LandauDamping.Limit.CauchyRepair.UniquenessPointwise
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction

/-!
# R9 Stage 2 — uniqueness **inside an explicit `H^k_m` class**

`_formalization/main_theorem_repairs_handoff.md`'s locked semantic decision 12 specialises
`thm:MV`'s uniqueness clause to a concrete regularity class rather than leaving it at bare `C¹`:
the solution is asked to take values in a moment-weighted Sobolev space `H^k_m` with `k` derivatives
and `m` velocity moments, both at a fixed finite order.  This module names that class and states
uniqueness within it.

## What the class is, concretely

`Limit.HkmSolution` bundles a solution of `eq:unreg-profile` with the landed class `UnregClass`.  In
the mixed-Fourier representation this repository works in, the two indices of decision 12's `H^k_m`
are:

* **`m = ⌊P.m⌋` velocity moments** — the retained range `multiIndexLeDeg d ⌊P.m⌋`, with
  `UnregClass.hq : d < 2⌊P.m⌋`, i.e. literally `m > d/2`; the moments are *named*, through
  `UnregProfileSolution.hvel`, as the `η`-derivatives of the zeroth moment, which is what makes
  "`m` velocity moments" and "`m` velocity derivatives of `f̂`" the same statement;
* **`k = p_mid = q₀ + d + 1` Sobolev derivatives** — the order at which `UnregClass.hbound` asks for
  a uniform size bound on the horizon, with `UnregClass.hq0 : q0Admissible P q0`, i.e. `q₀ > d`.  So
  `k > 2d + 1`, comfortably above decision 12's `k > d/2 + 1`.

Neither index is new: both are the orders the landed uniqueness machine already runs at.  Making
them the *class* is the point — it is what turns "uniqueness among all conceivable weak solutions"
into the standard PDE statement "uniqueness in `H^k_m`".

## The one hypothesis this module removes

`Limit.unreg_uniqueness_pointwise` asks for fibrewise continuity of **every** retained moment of
both solutions, because `UnregClass.hareg` supplies smoothness only at `α = 0`.  That gap is now
closed for free: `Limit.contDiff_moment_fibre` (`HkmClass/Shift.lean`) reads the naming equations
backwards and gives smoothness of every named fibre from smoothness of the zeroth one.  So
`Limit.HkmSolution.continuous_fibre` is a *theorem* about the class, and
`Limit.hkm_uniqueness_pointwise` carries two fewer hypotheses than the statement it specialises.

## What is still a hypothesis, and is disclosed

Exactly what `CauchyRepair/UniqClass.lean` already discloses for `thm:P15a-uniqueness`: the
pair-level analytic licences `UnregDiffLicense` (they mix the field of one solution with the data of
the other and so cannot be fields of a single-solution class) and the energy identity `henergy`
(`GATE-H1`).  This module adds none of its own.

## Interval and regime

The horizon `[0, T]`, every retained multi-index `|α| ≤ ⌊P.m⌋`, every lattice mode and every
velocity frequency; the physical corollary is at every position and every velocity.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Continuity of every retained fibre, from the class -/

/-- **Every retained moment fibre of a class member is continuous in the velocity frequency.**

`UnregClass.hareg` is stated at `α = 0` only.  `Limit.contDiff_moment_fibre_of_le` propagates it to
every retained `α` through the naming equations `UnregProfileSolution.hvel`, so no continuity
hypothesis is needed at `α ≠ 0` anywhere downstream.

The budget is exact and has slack: `hareg` is `C^{⌊m⌋+2}` (finite since 2026-09-06,
`MATH-R9-limit-class-membership` item (b1)) and a retained `α` spends at most `⌊m⌋` of it, so the
`α`-th fibre is `C^2` — more than the `C^0` this statement reads.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem UnregClass.continuous_fibre {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T M C_W gamma : ℝ} {N : ℕ} {U : UnregProfileSolution P W}
    (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) (k : LatticeVec d) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) => U.a t α k η := by
  have hdeg : (∑ i, α i) ≤ Nat.floor P.m := by rwa [mem_multiIndexLeDeg] at hα
  exact continuous_of_comp_xToEuclidean
    (contDiff_moment_fibre_of_le (n := 0) (isVelocityMomentFamilyOn_of_full _ (U.hvel t))
      (CU.hareg t) hα (by omega) k).continuous

/-! ## The class -/

/-- **The `H^k_m` uniqueness class of decision 12**, in this repository's mixed-Fourier
representation: a solution of `eq:unreg-profile` together with the landed size/regularity class at
`m = ⌊P.m⌋` named velocity moments and `k = p_mid = q₀ + d + 1` Sobolev derivatives.

Read the module docstring for the correspondence between `(k, m)` and the class's own fields, and
for why the pair-level licences are *not* fields here.

Faithfulness: weaker: `cleanLD.tex`'s classical-solution definition is bare `C¹`; this class is the
disclosed specialisation of decision 12, and it is stated on the coefficient side (a classical
solution is in the class when it is reconstructed from a member) rather than as a physical-space
norm. -/
structure HkmSolution (P : LDParameters d) (W : LatticeVec d → ℂ) (q0 T M C_W gamma : ℝ)
    (N : ℕ) where
  /-- The coefficient solution of `eq:unreg-profile`. -/
  toSolution : UnregProfileSolution P W
  /-- Its size, regularity, integrability and symmetry data at the fixed finite orders `(k, m)`. -/
  regularity : UnregClass P W q0 T M C_W gamma N toSolution

/-- `m > d/2`: the class's velocity-moment order is above the Sobolev-embedding threshold. -/
theorem HkmSolution.momentOrder_gt {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T M C_W gamma : ℝ} {N : ℕ} (S : HkmSolution P W q0 T M C_W gamma N) :
    d < 2 * Nat.floor P.m := S.regularity.hq

/-- `k > d`: the class's Sobolev order is above the dimension already before the `d + 1` that
`p_mid` adds. -/
theorem HkmSolution.sobolevOrder_gt {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T M C_W gamma : ℝ} {N : ℕ} (S : HkmSolution P W q0 T M C_W gamma N) :
    (d : ℝ) < q0 := S.regularity.hq0.lt_of_dim

/-! ## Uniqueness in the class -/

/-- **Uniqueness of the classical solution inside the `H^k_m` class, pointwise.**

Two members of `Limit.HkmSolution` with the same equilibrium and the same retained datum at `t = 0`
have the *same* coefficient field at every retained multi-index, every horizon time, every lattice
mode and every velocity frequency.

This is `Limit.unreg_uniqueness_pointwise` with its two fibrewise-continuity hypotheses discharged
from the class itself (`Limit.UnregClass.continuous_fibre`), which is what makes the statement one
about a *class* rather than about a class plus two extra assumptions.

Faithfulness: weaker: uniqueness is asserted inside `Limit.HkmSolution` (decision 12's disclosed
specialisation of `thm:MV`'s uniqueness clause), and the pair-level licences `UnregDiffLicense` and
the energy identity `henergy` remain hypotheses, exactly as on
`Limit.unreg_uniqueness_pointwise`. -/
theorem hkm_uniqueness_pointwise (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} (S S' : HkmSolution P W q0 T M C_W gamma N)
    (L : UnregDiffLicense P W q0 T S.toSolution S'.toSolution) (hT0 : 0 ≤ T)
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      HasDerivAt (fun s => sobolevNormQ q0
          (mixedCoeffUncurry ((S.toSolution.a s - S'.toSolution.a s) α)) ^ 2)
        (2 * (coeffPairing (sobolevMulCoeff q0 ((S.toSolution.a t - S'.toSolution.a t) α))
              (sobolevMulCoeff q0 (unregDiffRhs W t (S.toSolution.a t) (S'.toSolution.a t)
                S.toSolution.f0 α))).re) t)
    (h0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), S.toSolution.a 0 α = S'.toSolution.a 0 α) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        S.toSolution.a t α k η = S'.toSolution.a t α k η :=
  unreg_uniqueness_pointwise P S.toSolution S'.toSolution S.regularity S'.regularity L hT0
    henergy h0
    (fun t _ _ hα k => S.regularity.continuous_fibre t hα k)
    (fun t _ _ hα k => S'.regularity.continuous_fibre t hα k)

/-- **The physical corollary: the reconstructed classical solutions coincide.**

Two `H^k_m` solutions with the same equilibrium and the same retained datum reconstruct to the same
function of `(x, v)` at every horizon time.  Once the coefficient fields agree at every `(k, η)` —
which is `Limit.hkm_uniqueness_pointwise`, not an almost-everywhere statement — the double
inversion is applied to literally the same object, so no measure-theoretic step intervenes.

Faithfulness: weaker: same class and same two disclosed hypotheses as
`Limit.hkm_uniqueness_pointwise`; the conclusion is equality of the *reconstructions* of the two
solutions, which is `thm:MV`'s uniqueness clause for classical solutions presented in this
repository's mixed-Fourier form. -/
theorem hkm_profileReconstruction_eq (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} (S S' : HkmSolution P W q0 T M C_W gamma N)
    (L : UnregDiffLicense P W q0 T S.toSolution S'.toSolution) (hT0 : 0 ≤ T)
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      HasDerivAt (fun s => sobolevNormQ q0
          (mixedCoeffUncurry ((S.toSolution.a s - S'.toSolution.a s) α)) ^ 2)
        (2 * (coeffPairing (sobolevMulCoeff q0 ((S.toSolution.a t - S'.toSolution.a t) α))
              (sobolevMulCoeff q0 (unregDiffRhs W t (S.toSolution.a t) (S'.toSolution.a t)
                S.toSolution.f0 α))).re) t)
    (h0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), S.toSolution.a 0 α = S'.toSolution.a 0 α)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (S.toSolution.a t 0) x v
      = profileReconstruction (S'.toSolution.a t 0) x v := by
  have heq : S.toSolution.a t 0 = S'.toSolution.a t 0 := by
    funext k η
    exact hkm_uniqueness_pointwise P S S' L hT0 henergy h0 t ht 0
      (zero_mem_multiIndexLeDeg d (Nat.floor P.m)) k η
  rw [heq]

end

end Limit

end LandauDamping
