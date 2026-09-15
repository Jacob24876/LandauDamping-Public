import LandauDamping.Limit.GlobalData.Headline
import LandauDamping.Limit.GlobalData.PtwiseUniform

/-!
# R6/R7 — the pointwise density and field bounds at a **constructed** solution

`Limit.exists_ptwise_density_bound_of_globalData` and
`Limit.exists_fieldPtSq_bound_of_globalData` (`PtwiseInstance.lean`) hold at a
`LandauDamping.GlobalData` bundle. This module composes them with
`Limit.exists_globalData_of_classes` — item J3, which *exhibits* such a bundle from the admissible
classes alone — exactly as `Limit.global_bound_of_classes` composes `thm:P14-main` with the same
item. The result is the first statement in this project in which BMM's `lem:Ptwise` and
`cleanLD.tex`'s characteristic-line field bound hold **with no `GlobalData` hypothesis**, at a
coefficient family and density that the statement itself pins to the given datum and to
`eq:reg-profile`.

## Why the pinnings are part of the theorem

Exactly as in `Limit.global_bound_of_classes`: without `A 0 = f_in`, the `eq:reg-profile`
derivative clause and `ρ = densityTrace ε (A · 0)`, the all-zero family would satisfy the
conclusion (`run_acceleration.md` §7; `Limit.scatteringData_zero` is the live precedent). The two
new bounds are therefore stated at an exhibited, pinned `(A, ρ)`, and the constants `C_HL` and `K`
are bound **before** `ε₀`.

## ⚠ What "no `GlobalData` hypothesis" does and does not mean

**Unconditional on the bundle, not unconditional full stop.** Every disclosure of
`Limit.global_bound_of_classes` travels into this statement unchanged — the **three** surviving
remaining analytic input `hf0meas`, the
regularized-profile departures, `Limit.GevData`'s mode-uniform datum half and
`EquilibriumClass.hstar`'s weak-coupling threshold. Read that module's docstring; nothing here
weakens or discharges any of them. (The fourth licence, the order-`0` reflection symmetry
`hcconj`, is gone from both statements: it is now proved at the constructed solution by ODE
uniqueness — clause 12 of `Limit.exists_regProfileSolution_globalData13_unconditional`.)

**And one more, specific to this module.** The conclusion holds for **almost every** `t ∈ (0,T]`,
not for every `t` as BMM's `lem:Ptwise` states it. The null set is not in the estimate — all five
terms are bounded at every `t` — but in the Volterra equation itself: `GlobalData13.hvolt` gives
the density's Duhamel identity only `∀ᵐ t`, so `Volterra.Resolvent.volterra_solve` gives the
resolvent form only `∀ᵐ t`. See `Limit/GlobalData/PtwiseInstance.lean`.

## Interval and regime

Every horizon `T > 0`, every `ε₀ ∈ (0, ε_*]` at `Limit.epsStarAt`, `0 < ε ≤ 1`, `(d : ℝ) < q₀`,
`0 < C_W`, `γ_W ≥ 1`, `d < 2⌊m⌋`, `P.a < P.s`, `P.a < (3P.s−1)/2`, and `ε ≤ ε₁`. **No hypothesis
relating `λ₁` and `λ₂` appears anywhere** — that constraint belonged to the retired
`Limit.damping_modewise` route.

## Source

BMM arXiv:1311.2870 `lem:Ptwise` (`:1802-1912`); `cleanLD.tex` `thm:MV` (`:142-153`), field
clause. Register entries `_formalization/deferrals.yaml#MATH-R6R7-ptwise-column` and
`#MATH-MAIN-quantitative-endpoints`.

## Main theorems

* `Limit.ptwise_density_and_field_bound_of_classes` — `lem:Ptwise` and R7's field estimate at a
  constructed, pinned solution, with no `GlobalData` hypothesis.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- **R6/R7 Stage A at a constructed solution — `lem:Ptwise` and the field estimate, with no
`GlobalData` hypothesis.**

For every `T > 0` and every `ε₀ ∈ (0, ε_*]` with `SmallData` at the given datum, and for almost
every `t ∈ (0,T]`,

    ‖A ρ̂(t)‖²_{ℓ²_k} ≤ K·⟨t⟩·ε₀²        (BMM `lem:Ptwise`)

and, for every field-mode modulus `E` dominated by `|k|·|Ŵ(k)|·‖ρ̂(t,k)‖`,

    ∑_{k≠0} e^{2λ₂⟨k,kt⟩^s}·E(k)² ≤ K_F·ε₀²    (`cleanLD` `thm:MV`, field clause)

— the second **uniform in `t`**, with no `t` on the right at all. The family `A` and the density
`ρ` are exhibited and pinned exactly as in `Limit.global_bound_of_classes`: `A` starts at `f_in` at
every order, solves `eq:reg-profile`, and `ρ` is `A`'s own regularized density trace.

`K` and `K_F` are bound before `ε₀`, so the `ε₀²` is genuine. They are in fact bound before `ε`
too — this theorem is `Limit.ptwise_density_and_field_bound_uniform_of_classes` read at one scale,
and the *uniform* form is the one R10 carrier (b) needs. What is lost here is only the
quantifier order: at a fixed `ε` the reader cannot tell that the same triple serves every scale.

Faithfulness: **weaker** — `Limit.global_bound_of_classes`'s disclosures all travel here unchanged
(see that module's docstring), and the conclusion holds for almost every `t ∈ (0,T]` where the
source states every `t ∈ [0,T★]`, because the constructed solution's Volterra identity
(`GlobalData13.hvolt`) is itself only an almost-everywhere statement. -/
theorem ptwise_density_and_field_bound_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s) (hathr : P.a < (3 * P.s - 1) / 2)
    {ε q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (D : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (heps_le : ε ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (rho : ℝ → LatticeVec d → ℂ) (C_HL K KF : ℝ),
      0 ≤ C_HL ∧ 0 ≤ K ∧ 0 ≤ KF
        ∧ (∀ α : Fin d → ℕ, A 0 α = f_in α)
        ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              HasDerivAt (fun s => A s α k η) (regProfileRhs ε W f0 t (A t) α k η) t)
        ∧ (∀ (t : ℝ) (k : LatticeVec d), rho t k = FieldTrace.densityTrace ε (A t 0) t k)
        ∧ 0 < epsStarAt d P
            (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
            (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
            (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL
        ∧ ∀ eps0 : ℝ, 0 < eps0 →
            eps0 ≤ epsStarAt d P
                (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
                (CsharpQ P C_W gamma) (CflatQ P C_W gamma) (CTreg d (Nat.floor P.m) P)
                (Cb1Of P) (Cb2Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
                (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W C_HL →
            SmallDataAt P lam' (fun α => mixedCoeffUncurry (f_in α)) eps0 →
            ∀ T : ℝ, 0 < T →
              ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
                rhoPtSq P rho t ≤ ENNReal.ofReal (K * jbr t * eps0 ^ 2)
                  ∧ ∀ E : LatticeVec d → ℝ, (∀ k : LatticeVec d, 0 ≤ E k) →
                      (∀ k : LatticeVec d, k ≠ 0 →
                        E k ≤ latticeNorm k * ‖W k‖ * ‖rho t k‖) →
                      ∑' k : {k : LatticeVec d // k ≠ 0},
                          ENNReal.ofReal (Real.exp (2 * P.lam2
                              * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) * E k.1 ^ 2)
                        ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  classical
  -- the ε-uniform triple, read at this one scale: everything below is `∃ C_HL K K_F, ∀ ε`
  -- instantiated at the given `ε`, and the only thing lost is the uniformity itself
  obtain ⟨C_HL, K, KF, hC0, hK0, hKF0, heps0pos, hfam⟩ :=
    ptwise_density_and_field_bound_uniform_of_classes P hq has hathr hd hCW hgam W hW hWconj
      EC IC D GD hf0conj hinconj hNin hf0meas
  obtain ⟨A, rho, hInit, hEqn, hRho, hmain⟩ := hfam ε hε hε1 heps_le
  exact ⟨A, rho, C_HL, K, KF, hC0, hK0, hKF0, hInit, hEqn, hRho, heps0pos, hmain⟩

end

end Limit

end LandauDamping
