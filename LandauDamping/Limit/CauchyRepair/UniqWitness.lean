import LandauDamping.Limit.CauchyRepair.Uniqueness

/-!
# `thm:P15a-uniqueness` is not vacuous

Blueprint item 46. `run_acceleration.md` §7 and §8.4: a uniqueness theorem over an uninhabitable
class closes nothing, and it must be inhabited **in the same slice** as the class and the theorem —
not later. §7 adds that the all-zero datum alone is not enough, so the witness below is
parametrized by an **arbitrary** zero-mode-supported velocity-moment family, exactly as `GATE-D(b)`
did in P10.

## Why the stationary homogeneous family discharges everything

A spatially homogeneous datum generates **no** bare field
(`Limit.bareFieldCoeff_eq_zero_of_homogeneous`: `bareTrace` is evaluation at `η = t·k`, so at
`k ≠ 0` the datum vanishes and at `k = 0` the `k_j` prefactor does). With the field identically
zero:

* every shear is the zero family, so all ten `ShearSummable` fields of `Limit.UnregDiffLicense`
  are `summable_zero`;
* every family in `Limit.CancelLicense` is identically zero, so its eight analytic slots are
  `summable_zero` / `integrable_zero` and its `hcommmeas` is `aestronglyMeasurable_const`;
* the right-hand side of the difference equation vanishes, so the pairing does, and the family is
  stationary — hence `GATE-H1`'s energy input is `hasDerivAt_const`.

The class fields are the datum's own size, regularity and symmetry, threaded from hypotheses.

⚠ **What this does and does not show.** It shows that the *hypothesis set* of
`Limit.unreg_uniqueness` is simultaneously satisfiable on a family with one free parameter — which
is what non-vacuity means for a uniqueness statement. It does not (and cannot) exhibit two solutions
in the class that *disagree*: that is exactly what the theorem forbids.

`unregDiffLicense_of_homogeneous` is deliberately stated for two **independent** homogeneous
solutions, so the licence bundle is seen to be inhabited on a two-parameter family and not only on
the diagonal.

## Interval and regime

Every horizon `T ≥ 0`, every `d ≥ 1`, every admissible `q_0`; no `ε` anywhere.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`, `thm:P15a-uniqueness`
(`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D item 46): inhabitation, with no source
label of its own.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The licences at a vanishing field -/

/-- Every shear against the vanishing field is summable, trivially. -/
theorem shearSummable_of_eq_zero (t : ℝ) {E : LatticeVec d → Fin d → ℂ}
    (hE : E = fun _ _ => (0 : ℂ)) (u : Fin d → MixedCoeffField d d) :
    ShearSummable t E u := by
  intro k η j
  subst hE
  simp

/-- The pairing against the zero field vanishes. -/
theorem coeffPairing_zero_right (a : MixedCoeffField d d) :
    coeffPairing a (fun _ _ => (0 : ℂ)) = 0 := by
  rw [coeffPairing]
  simp

/-- **`eq:P15a-exact-cancel`'s eight licences, and the commutator's measurability, hold identically
at the vanishing field**: every family in sight is the zero family. This is what makes the licence
bundle of `thm:P15a-uniqueness` satisfiable rather than merely stateable. -/
theorem cancelLicense_of_eq_zero (q t : ℝ) {E : LatticeVec d → Fin d → ℂ}
    (hE : E = fun _ _ => (0 : ℂ)) (g : MixedCoeffField d d) : CancelLicense q t E g := by
  subst hE
  have hI : ∀ (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      shearPairingIntegrand t (fun (_ : LatticeVec d) (_ : Fin d) => (0 : ℂ))
        (sobolevMulCoeff q g) k l η = 0 := by
    intro k l η
    rw [shearPairingIntegrand_apply]
    simp
  have hcomm : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      commCoeff q t (fun (_ : LatticeVec d) (_ : Fin d) => (0 : ℂ)) g k η = 0 := by
    intro k η
    rw [commCoeff_apply]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k η
    simp
  · intro k η
    simp
  · intro k l
    have hfun : shearPairingIntegrand t (fun (_ : LatticeVec d) (_ : Fin d) => (0 : ℂ))
        (sobolevMulCoeff q g) k l = fun _ => (0 : ℂ) := funext (hI k l)
    rw [hfun]
    exact aestronglyMeasurable_const
  · intro k
    simp [hI]
  · simp [shearPairing_apply, hI]
  · intro k
    have hfun : (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        shearPairingIntegrand t (fun (_ : LatticeVec d) (_ : Fin d) => (0 : ℂ))
          (sobolevMulCoeff q g) k l η) = fun _ => (0 : ℂ) := by
      funext η
      simp [hI]
    rw [hfun]
    exact integrable_zero _ _ _
  · intro k
    have hfun : (fun η : EuclideanSpace ℝ (Fin d) =>
        (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
          * commCoeff q t (fun (_ : LatticeVec d) (_ : Fin d) => (0 : ℂ)) g k η)
        = fun _ => (0 : ℂ) := by
      funext η
      rw [hcomm k η]
      ring
    rw [hfun]
    exact integrable_zero _ _ _
  · simp [hcomm]
  · have hfun : mixedCoeffUncurry
        (commCoeff q t (fun (_ : LatticeVec d) (_ : Fin d) => (0 : ℂ)) g)
        = (0 : CoeffIndex d d → ℂ) := by
      funext p
      exact hcomm p.1 p.2
    rw [hfun]
    exact aestronglyMeasurable_const

/-- **The pair-level licences hold for any two spatially homogeneous solutions.** A zero-mode
supported datum generates no bare field, so every shear in `UnregDiffLicense` is the zero family and
every summability and integrability slot is discharged by `summable_zero` / `integrable_zero`.

Stated for two *independent* homogeneous solutions, not only for a solution against itself: the
licence bundle is genuinely inhabited on a two-parameter family. -/
theorem unregDiffLicense_of_homogeneous {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T : ℝ} (U U' : UnregProfileSolution P W)
    (hU : ∀ (t : ℝ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), U.a t 0 k η = 0)
    (hU' : ∀ (t : ℝ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), U'.a t 0 k η = 0) :
    UnregDiffLicense P W q0 T U U' := by
  have hEU : ∀ t : ℝ, bareFieldCoeff W (U.a t 0) t = fun _ _ => (0 : ℂ) :=
    fun t => bareFieldCoeff_eq_zero_of_homogeneous W (U.a t 0) (hU t) t
  have hEU' : ∀ t : ℝ, bareFieldCoeff W (U'.a t 0) t = fun _ _ => (0 : ℂ) :=
    fun t => bareFieldCoeff_eq_zero_of_homogeneous W (U'.a t 0) (hU' t) t
  have hEd : ∀ t : ℝ,
      bareFieldCoeff W ((U.a t - U'.a t) 0) t = fun _ _ => (0 : ℂ) := by
    intro t
    refine bareFieldCoeff_eq_zero_of_homogeneous W ((U.a t - U'.a t) 0) ?_ t
    intro k hk η
    have h1 := hU t k hk η
    have h2 := hU' t k hk η
    simp only [Pi.sub_apply, h1, h2]
    ring
  exact
    { hgradU := fun t _ α _ => shearSummable_of_eq_zero t (hEU t) _
      hgradU' := fun t _ α _ => shearSummable_of_eq_zero t (hEU' t) _
      hgradDiff := fun t _ α _ => shearSummable_of_eq_zero t (hEd t) _
      hmomUU := fun t _ α _ => shearSummable_of_eq_zero t (hEU t) _
      hmomU'U := fun t _ α _ => shearSummable_of_eq_zero t (hEU' t) _
      hmomU'U' := fun t _ α _ => shearSummable_of_eq_zero t (hEU' t) _
      hmomDiff := fun t _ α _ => shearSummable_of_eq_zero t (hEd t) _
      hmomTail := fun t _ α _ => shearSummable_of_eq_zero t (hEU' t) _
      hmomTop := fun t _ α _ => shearSummable_of_eq_zero t (hEU' t) _
      hmomLow := fun t _ α _ => shearSummable_of_eq_zero t (hEU' t) _
      hcancel := fun t _ α _ => cancelLicense_of_eq_zero q0 t (hEU' t) _ }

/-! ## Item 46 — the class is inhabited, and the theorem has an instance -/

/-- **Item 46, first half — the uniqueness class is inhabited.** At the stationary homogeneous
family of `Limit.unregProfileSolution_of_zeroMode`, with the size, regularity and symmetry data of
the datum supplied, `UnregClass` holds.

Parametrized by an **arbitrary** zero-mode-supported velocity-moment family `b`: the all-zero datum
alone would not establish non-vacuity (`run_acceleration.md` §7).

Faithfulness: exact (inhabitation; no source label). -/
theorem unregClass_of_zeroMode (P : LDParameters d) (W : LatticeVec d → ℂ)
    {q0 T M C_W gamma : ℝ} {N : ℕ}
    (hq : d < 2 * Nat.floor P.m) (hq0 : q0Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (b f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hbvel : IsVelocityMomentFamily b)
    (hbmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α)) (coeffMeasure d d))
    (hbhom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), b α k η = 0)
    (hbconj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      b 0 (-k) (-η) = (starRingEnd ℂ) (b 0 k η))
    (hbreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b 0 m (xToEuclidean ζ)))
    (hbS3 : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * b 0 k (xToEuclidean ζ)))
    (hbS3mid : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * b 0 k (xToEuclidean ζ)))
    (hbL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf (uniqSigma q0 d) d) 0 0 k ξ * ‖b α k ξ‖) ^ 2))
    (hbfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf (uniqSigma q0 d) d))
        (mixedCoeffUncurry (b α)) ≠ ⊤)
    (hbbound : xmidNorm P (uniqSigma q0 d) (fun α => mixedCoeffUncurry (b α)) ≤ M)
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0)
    (hf0meas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (f0 α)) (coeffMeasure d d))
    (hf0fin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf q0 d)) (mixedCoeffUncurry (f0 α)) ≠ ⊤)
    (hf0bound : xmidNorm P q0 (fun α => mixedCoeffUncurry (f0 α)) ≤ M)
    (hf0reg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (hf0L2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf (q0 + 1) d) 0 0 k ξ * ‖f0 α k ξ‖) ^ 2)) :
    ∃ U : UnregProfileSolution P W, U.a = (fun _ => b) ∧ U.f0 = f0
      ∧ Nonempty (UnregClass P W q0 T M C_W gamma N U) := by
  obtain ⟨U, hUa, hUf0⟩ :=
    unregProfileSolution_of_zeroMode P W b f0 hbvel hbmeas hbhom hf0vel hf0hom
  refine ⟨U, hUa, hUf0, ⟨⟨hq, hq0, hN, hCW, hgam, hW, hWconj, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro t k η
    simp only [hUa]
    exact hbconj k η
  · intro t m
    simp only [hUa]
    exact CoordSobolev.contDiff_nat_of_infty (hbreg m) (Nat.floor P.m + 2)
  · intro t k
    simp only [hUa]
    exact hbS3 k
  · intro t k
    simp only [hUa]
    exact hbS3mid k
  · intro t k α hα
    simp only [hUa]
    exact hbL2 k α hα
  · intro t α hα
    simp only [hUa]
    exact hbfin α hα
  · intro t _
    simp only [hUa]
    exact hbbound
  · intro α
    simp only [hUf0]
    exact hf0meas α
  · intro α hα
    simp only [hUf0]
    exact hf0fin α hα
  · simp only [hUf0]
    exact hf0bound
  · intro m
    simp only [hUf0]
    exact CoordSobolev.contDiff_nat_of_infty (hf0reg m) (Nat.floor P.m + 2)
  · intro k α hα
    simp only [hUf0]
    exact hf0L2 k α hα

/-- **Item 46, second half — `thm:P15a-uniqueness` has a non-vacuous instance.**

At an arbitrary zero-mode-supported velocity-moment family, **every** hypothesis of
`Limit.unreg_uniqueness` holds simultaneously — the class, the pair-level licences, the `GATE-H1`
energy input and the matching initial data — and the theorem's conclusion is obtained *by applying
it*, not by restating it.

The energy input is discharged because the family is **stationary**: the difference is constant in
time, so the squared norm has derivative `0`, and the right-hand side of the difference equation
vanishes identically with the bare field.

Faithfulness: exact (inhabitation; no source label). `run_acceleration.md` §7/§8.4 requires this in
the same slice as items 41 and 45, and it is. -/
theorem unreg_uniqueness_nonvacuous (P : LDParameters d) (W : LatticeVec d → ℂ)
    {q0 T M C_W gamma : ℝ} {N : ℕ} (hT0 : 0 ≤ T)
    (hq : d < 2 * Nat.floor P.m) (hq0 : q0Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (b f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hbvel : IsVelocityMomentFamily b)
    (hbmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α)) (coeffMeasure d d))
    (hbhom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), b α k η = 0)
    (hbconj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      b 0 (-k) (-η) = (starRingEnd ℂ) (b 0 k η))
    (hbreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b 0 m (xToEuclidean ζ)))
    (hbS3 : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * b 0 k (xToEuclidean ζ)))
    (hbS3mid : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * b 0 k (xToEuclidean ζ)))
    (hbL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf (uniqSigma q0 d) d) 0 0 k ξ * ‖b α k ξ‖) ^ 2))
    (hbfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf (uniqSigma q0 d) d))
        (mixedCoeffUncurry (b α)) ≠ ⊤)
    (hbbound : xmidNorm P (uniqSigma q0 d) (fun α => mixedCoeffUncurry (b α)) ≤ M)
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0)
    (hf0meas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (f0 α)) (coeffMeasure d d))
    (hf0fin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf q0 d)) (mixedCoeffUncurry (f0 α)) ≠ ⊤)
    (hf0bound : xmidNorm P q0 (fun α => mixedCoeffUncurry (f0 α)) ≤ M)
    (hf0reg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (hf0L2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf (q0 + 1) d) 0 0 k ξ * ‖f0 α k ξ‖) ^ 2)) :
    ∃ (U : UnregProfileSolution P W) (CU : UnregClass P W q0 T M C_W gamma N U)
      (L : UnregDiffLicense P W q0 T U U), U.a = (fun _ => b) ∧ U.f0 = f0
      ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          HasDerivAt (fun s => sobolevNormQ q0 (mixedCoeffUncurry ((U.a s - U.a s) α)) ^ 2)
            (2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U.a t) α))
                  (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U.a t) U.f0 α))).re) t)
      ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          mixedCoeffUncurry (U.a t α) =ᵐ[coeffMeasure d d] mixedCoeffUncurry (U.a t α) := by
  classical
  obtain ⟨U, hUa, hUf0, ⟨CU⟩⟩ := unregClass_of_zeroMode P W (T := T) (M := M) hq hq0 hN hCW hgam
    hW hWconj b f0 hbvel hbmeas hbhom hbconj hbreg hbS3 hbS3mid hbL2 hbfin hbbound hf0vel hf0hom
    hf0meas hf0fin hf0bound hf0reg hf0L2
  have hhom : ∀ (t : ℝ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), U.a t 0 k η = 0 := by
    intro t k hk η
    simp only [hUa]
    exact hbhom 0 k hk η
  have hL : UnregDiffLicense P W q0 T U U :=
    unregDiffLicense_of_homogeneous U U hhom hhom
  have henergy : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      HasDerivAt (fun s => sobolevNormQ q0 (mixedCoeffUncurry ((U.a s - U.a s) α)) ^ 2)
        (2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U.a t) α))
              (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U.a t) U.f0 α))).re) t := by
    intro t _ α _
    have hrhs : unregDiffRhs W t (U.a t) (U.a t) U.f0 α = (fun _ _ => (0 : ℂ)) := by
      have hE : bareFieldCoeff W ((U.a t - U.a t) 0) t = fun _ _ => (0 : ℂ) := by
        refine bareFieldCoeff_eq_zero_of_homogeneous W ((U.a t - U.a t) 0) ?_ t
        intro k hk η
        simp
      have hE' : bareFieldCoeff W (U.a t 0) t = fun _ _ => (0 : ℂ) :=
        bareFieldCoeff_eq_zero_of_homogeneous W (U.a t 0) (hhom t) t
      funext k η
      rw [unregDiffRhs, hE, hE']
      simp only [shearDot_zero_field, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [hrhs]
    have hsm : sobolevMulCoeff q0
        (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
        = fun _ _ => (0 : ℂ) := by
      funext k η
      rw [sobolevMulCoeff_apply]
      ring
    rw [hsm, coeffPairing_zero_right]
    have hfun : (fun s : ℝ =>
        sobolevNormQ q0 (mixedCoeffUncurry ((U.a s - U.a s) α)) ^ 2)
        = fun _ : ℝ => (0 : ℝ) := by
      funext s
      have hz : (U.a s - U.a s) α = (0 : MixedCoeffField d d) := by
        funext k η
        simp
      have hu : mixedCoeffUncurry ((U.a s - U.a s) α) = (0 : CoeffIndex d d → ℂ) := by
        rw [hz]
        funext p
        rfl
      rw [hu, sobolevNormQ_zero_field]
      ring
    rw [hfun]
    simpa using hasDerivAt_const t (0 : ℝ)
  exact ⟨U, CU, hL, hUa, hUf0, henergy,
    unreg_uniqueness P U U CU CU hL hT0 henergy (fun α _ => rfl)⟩

end

end Limit

end LandauDamping
