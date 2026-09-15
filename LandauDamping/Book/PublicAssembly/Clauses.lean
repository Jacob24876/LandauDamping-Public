import LandauDamping.Limit.GlobalData.PtwiseHeadline
import LandauDamping.Parameters.PublicBridge

/-!
# R10 Stage 1b — `thm:MV`'s field and scattering displays, at `thm:MV`'s own binders

`Limit.ptwise_density_and_field_bound_of_classes` and `Limit.weighted_scattering_rate` are the two
landed estimates behind `thm:MV`'s last two displays. Both are stated at an `LDParameters d`, and
both carry parameter-side hypotheses (`hq`, `has`, `hathr`, `hbudget`) that an arbitrary
`LDParameters` does not supply. This module reads them at R1's public witness
`Limit.publicLDParameters`, where all four discharge, so the displays appear with **only**
`thm:MV`'s own parameters — `d`, `s`, `λ₁`, `λ₂`, `m`, `C_W` — and none of `s_∗, b, σ, λ_∞, a, δ`.

## The scattering exponent becomes unconditional here

`Limit.weighted_scattering_rate` gives `thm:MV`'s **printed** exponent `(λ₁−λ₂)/10` under one
hypothesis, the radius comparison `hbudget : scatDecayRate P ≤ λ_∞`, and that hypothesis is the
whole of what `_formalization/deferrals.yaml#MATH-R6-unweighted-decay` still records as open on
the scattering half. At the public parameters it is **not** a hypothesis:
`Limit.publicLDParameters_scatDecayRate_le_lamInf` discharges it, because R1 chose
`λ_∞ := (λ₁+9λ₂)/10`, which meets `λ₁ + 9λ₂ ≤ 10λ_∞` with equality. So
`Limit.public_scattering_rate` below states the source's display at the source's own rate with no
radius hypothesis at all — the only thing it is conditional on is the `Limit.ScatteringData`
bundle.

## What each is still conditional on

* `Limit.public_scattering_rate` — on `SD : Limit.ScatteringData`, deliberately an **arbitrary**
  member of that class, which is what makes the theorem reusable. It is therefore an implication,
  not in itself a statement about the solution this project builds. **Since 2026-09-11 the bundle
  is inhabited at this project's own `ε`-limit carrier** by
  `Limit.GlobalEquationFamily.globalScatteringData`, and `Limit.thm_MV_public_global` applies this
  clause to it; `_formalization/deferrals.yaml#MATH-R6-scatteringdata-unconstructed` is closed. (An
  earlier revision of this paragraph said no declaration but the all-zero witness
  `Limit.scatteringData_zero` constructs the bundle; that has not been true since that date.)
* `Limit.public_field_damping` — on the admissible classes (`EquilibriumClass`, `InitialClassAt`,
  `MomentData`, `GevData`), on the datum's two conjugate-reflection pins (`MATH-P08-Wreal`), and
  on the remaining analytic input `hf0meas` of
  `_formalization/deferrals.yaml#DEC-P23-headline-licences`. Nothing here discharges any of them.
  It is also a statement about the `ε`-**regularized** solution at a fixed `ε > 0`, not about the
  `ε → 0` limit whose classical reconstruction `Book/PublicAssembly/Existence.lean` produces; see
  `Book/PublicAssembly.lean`'s disclosure block for what that costs.

## Interval and regime

`d ≥ 1`; `1/3 < s < 1`; `0 < λ₂ < λ₁`; `m > d + 4`. For the field bound additionally
`0 < ε ≤ 1`, `d < q₀`, `0 < C_W`, `γ_W ≥ 1`, and `ε ≤ ε₁` of `eq:P13-eps0`; the conclusion holds
for **almost every** `t ∈ (0,T]`, inherited unchanged from
`Limit.ptwise_density_and_field_bound_of_classes` (the constructed solution's Volterra identity is
itself only an almost-everywhere statement). For the scattering rate: every `t ≥ 0`.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), the field and scattering displays.

## The scattering display is stated with its non-vacuity pins

`gevL2Norm` is `Real.sqrt ∘ ENNReal.toReal` of an `ℝ≥0∞`-valued functional, so it reads the junk
value `0` on a field whose Gevrey functional is `⊤`. A scattering display that only bounds
`gevL2Norm λ₂ s (g(t) − g_∞)` is therefore satisfied by an arbitrary `L²` profile with no Gevrey
decay at all. Both statements below carry the two conjuncts that remove that reading — `g_∞` lies
in `e^{λ₂⟨∇⟩^s}L²` with norm `≤ 2K_Eε₀`, and the displayed difference has finite functional — from
`Limit.weighted_scattering_rate_pinned`.

## Main declarations

* `Limit.publicScatConst` — the display's constant, named so it can be bound before the datum.
* `Limit.public_scattering_rate_at` — the display at that named constant.
* `Limit.public_scattering_rate` — the same with the constant existentially bound.
* `Limit.public_field_damping`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The scattering display -/

/-- **The constant of `thm:MV`'s scattering display, named.**

`Limit.weighted_scattering_rate`'s closed form, `scatDecayConst + #{|α| ≤ N}·4K_E`. It is named
because `thm:MV` requires the constant to be chosen **before** the datum and before the smallness
scale `ε₀`, and an existentially bound `C` cannot be hoisted past a quantifier it sits under; the
headline `Limit.thm_MV_public_global` instantiates this `def` outside both. Every argument is a
parameter of the `Limit.ScatteringData` bundle, none of them the datum. -/
noncomputable def publicScatConst (d : ℕ) (P : LDParameters d) (C_W KRho KEner CDuh : ℝ)
    (N : ℕ) : ℝ :=
  scatDecayConst P C_W KRho CDuh + (multiIndexLeDeg d N).card * (4 * KEner)

theorem publicScatConst_nonneg (P : LDParameters d) {C_W KRho KEner CDuh : ℝ} (N : ℕ)
    (hCW : 0 < C_W) (hKRho : 0 ≤ KRho) (hKEner : 0 ≤ KEner) (hCDuh : 0 ≤ CDuh) :
    0 ≤ publicScatConst d P C_W KRho KEner CDuh N := by
  have h1 : (0 : ℝ) ≤ scatDecayConst P C_W KRho CDuh :=
    scatDecayConst_nonneg P hCW hKRho hCDuh
  have h2 : (0 : ℝ) ≤ ((multiIndexLeDeg d N).card : ℝ) * (4 * KEner) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [publicScatConst]
  linarith

/-- **`thm:MV`'s scattering display at the named constant**, with the two pins that keep it from
being vacuous.

For every `t ≥ 0`,

    ∑_{|α| ≤ m−1} ‖e^{λ₂⟨∇_{z,v}⟩^s}(v^α(g(t) − g_∞))‖_{L²} ≤ C·ε₀·e^{−((λ₁−λ₂)/10)⟨t⟩^s} ,

with the exponent **exactly** the source's `(λ₁−λ₂)/10` and `C = publicScatConst …` displayed
rather than existentially bound. The moment order is the source's own `m − 1`, and `λ₂`, `s` are
the source's own radius and exponent — no internal radius `λ_∞` and no internal exponent `s_∗`
appears.

## Why the second and third conjuncts are part of the statement

`gevL2Norm λ₂ s` is `Real.sqrt ∘ ENNReal.toReal` of an `ℝ≥0∞`-valued functional, so it reads the
**junk value `0`** whenever that functional is `⊤`. A display bounding only `gevL2Norm λ₂ s (g(t) −
g_∞)` is therefore satisfied by *any* `g_∞ ∈ L²` with no Gevrey decay at all, and asserts nothing.
The two conjuncts below remove that reading: the limiting profile itself lies in the Gevrey space
`e^{λ₂⟨∇⟩^s}L²` with norm at most `2K_Eε₀` (inherited from `eq:P15-limit-bounds` at the internal
radius `λ_∞ > λ₂`), and the displayed difference has finite functional at every retained index and
every `t ≥ 0`, so the left-hand side of the display is a genuine norm.

The radius-budget hypothesis of `Limit.weighted_scattering_rate` is *discharged* here rather than
carried: R1's witness `λ_∞ = (λ₁+9λ₂)/10` meets it with equality
(`Limit.publicLDParameters_scatDecayRate_le_lamInf`).

Faithfulness: **weaker** — conditional on `SD : Limit.ScatteringData`, and stated at the narrowed
exponent range `s ∈ (1/3,1)` with the strengthened moment order `m > d+4` (locked decisions 11 and
13). -/
theorem public_scattering_rate_at {s lam1 lam2 : ℝ} {m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {W : LatticeVec d → ℂ} {C_W gamma KRho KEner eps0 CDuh : ℝ} {mrange qtr : ℕ}
    (SD : ScatteringData P W C_W gamma (m - 1) mrange qtr KRho KEner eps0 CDuh) :
    ∃ finf : (Fin d → ℕ) → CoeffIndex d d → ℂ,
      (∀ α : Fin d → ℕ, MemLp (finf α) 2 (coeffMeasure d d))
        ∧ (∀ α ∈ multiIndexLeDeg d (m - 1),
            weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam2 s) (finf α) ≠ ⊤
              ∧ gevL2Norm lam2 s (finf α) ≤ 2 * KEner * eps0)
        ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d (m - 1),
            weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam2 s)
              (mixedCoeffUncurry (SD.f t α) - finf α) ≠ ⊤)
        ∧ ∀ t : ℝ, 0 ≤ t →
            (∑ α ∈ multiIndexLeDeg d (m - 1),
                gevL2Norm lam2 s (mixedCoeffUncurry (SD.f t α) - finf α))
              ≤ publicScatConst d
                  (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
                  C_W KRho KEner CDuh (m - 1)
                * eps0 * Real.exp (-((lam1 - lam2) / 10 * jbr t ^ s)) := by
  subst hP
  obtain ⟨finf, hmem, hpin, hfindiff, hmain⟩ :=
    weighted_scattering_rate_pinned SD publicLDParameters_scatDecayRate_le_lamInf
  refine ⟨finf, hmem, ?_, ?_, ?_⟩
  · simpa using hpin
  · simpa using hfindiff
  · intro t ht
    have h := hmain t ht
    simpa [scatRate, publicScatConst] using h

/-- **`thm:MV`'s scattering display, at `thm:MV`'s own binders and at its printed rate.**

`Limit.public_scattering_rate_at` with the constant existentially bound, which is `thm:MV`'s own
reading ("there exists `C`"). The two non-vacuity pins of that theorem travel unchanged; see its
docstring for why they are part of the statement.

Faithfulness: **weaker** — conditional on `SD : Limit.ScatteringData`, and stated at the narrowed
exponent range `s ∈ (1/3,1)` with the strengthened moment order `m > d+4` (locked decisions 11 and
13). The constant is bound **after** the bundle here; `Limit.thm_MV_public_global` uses
`public_scattering_rate_at` instead, precisely so that its scattering constant can be displayed
before the datum. -/
theorem public_scattering_rate {s lam1 lam2 : ℝ} {m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {W : LatticeVec d → ℂ} {C_W gamma KRho KEner eps0 CDuh : ℝ} {mrange qtr : ℕ}
    (SD : ScatteringData P W C_W gamma (m - 1) mrange qtr KRho KEner eps0 CDuh) :
    ∃ (finf : (Fin d → ℕ) → CoeffIndex d d → ℂ) (C : ℝ),
      0 ≤ C
        ∧ (∀ α : Fin d → ℕ, MemLp (finf α) 2 (coeffMeasure d d))
        ∧ (∀ α ∈ multiIndexLeDeg d (m - 1),
            weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam2 s) (finf α) ≠ ⊤
              ∧ gevL2Norm lam2 s (finf α) ≤ 2 * KEner * eps0)
        ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d (m - 1),
            weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam2 s)
              (mixedCoeffUncurry (SD.f t α) - finf α) ≠ ⊤)
        ∧ ∀ t : ℝ, 0 ≤ t →
            (∑ α ∈ multiIndexLeDeg d (m - 1),
                gevL2Norm lam2 s (mixedCoeffUncurry (SD.f t α) - finf α))
              ≤ C * eps0 * Real.exp (-((lam1 - lam2) / 10 * jbr t ^ s)) := by
  obtain ⟨finf, hmem, hpin, hfindiff, hmain⟩ :=
    public_scattering_rate_at hd hs_lo hs_hi hlam2pos hlam21 hm hP SD
  exact ⟨finf, _,
    publicScatConst_nonneg _ (m - 1) SD.hCW SD.hKRho SD.hKEner SD.hCDuh,
    hmem, hpin, hfindiff, hmain⟩

/-! ## The field display -/

/-- **`thm:MV`'s Landau-damping display for the electric field, at `thm:MV`'s own binders.**

At the velocity-moment family `A` and density `ρ` that the theorem **exhibits** — `A` starts at
the datum `f^{in}` at every order, `A` solves `eq:reg-profile` on the forward half-line, and `ρ` is
`A`'s own regularized density trace, so the all-zero family does not satisfy the conclusion —
there are `ε_* > 0` and `K_F ≥ 0`, both bound before `ε₀`, such that for every `ε₀ ∈ (0, ε_*]`
with `SmallData` at the datum, every horizon `T > 0`, almost every `t ∈ (0,T]`, and every
field-mode modulus `E` dominated by `|k|·|Ŵ(k)|·|ρ̂(t,k)|`,

    ∑_{k ≠ 0} e^{2λ₂⟨k, t k⟩^s}·E(k)² ≤ K_F·ε₀²

— which is `‖e^{λ₂⟨∇_x, t∇_x⟩^s}E_F(t)‖²_{L²_x} ≤ K_F ε₀²`, uniform in `t`, at the source's own
`λ₂` and `s`. R1's parameter discharge is what removes `hq`, `has` and `hathr`; `ε_*` and `K_F`
are existentially bound here rather than displayed as `Limit.epsStarAt`'s twelve-argument closed
form.

## ⚠ The quantifier order here is **not** the source's, and the fixed version is elsewhere

`thm:MV` chooses `ε_*` and `C` from the fixed parameters and the displayed analytic bounds for
`f^0` — i.e. **before** the datum `h_in` (locked decision 4 of
`_formalization/main_theorem_repairs_handoff.md`, and `AGENTS.md`'s non-negotiable *constants
uniform-by-type* rule). In this theorem `f_in`, `MD`, `GD` are binders and `ε_*`, `K_F` are
existentially bound in the **conclusion**, so the statement as written permits them to depend on
the datum. They do not — the proof takes them from
`Limit.ptwise_density_and_field_bound_of_classes`, whose witnesses are `Limit.epsStarAt` and
`Limit.exists_fieldPtSq_bound_of_globalData`'s constant, neither of which reads `f_in` — but the
statement does not say so, and an earlier version of this docstring claimed the order *was* the
source's. It was not.

`Limit.thm_MV_public_global` is the version where this is repaired at the level of the statement:
there `K_F`, `ε_*` and the scattering constant are existentially bound **before** the datum
quantifier, via `Limit.exists_uniform_fieldCoeff_bound_of_classes`'s own hoisted shape. This
fixed-`ε` sibling is retained unchanged for its consumers; the residual restructuring of the
`ptwise_density_*` chain that would fix it here too is
`_formalization/deferrals.yaml#DEC-R11-fieldclause-constant-order`.

Faithfulness: **weaker** — every disclosure of `Limit.ptwise_density_and_field_bound_of_classes`
travels here unchanged: the equilibrium fibre-measurability input `hf0meas`
(`DEC-P23-headline-licences`), the almost-every-`t` conclusion where the source states every `t`,
and the fact that this is the `ε`-**regularized** solution at a fixed `ε > 0` rather than the
`ε → 0` limit `thm:MV` is about; **and** the constant/threshold quantifier order above, where the
source binds them before `h_in` and this statement binds them after. -/
theorem public_field_damping {s lam1 lam2 : ℝ} {m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {ε q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq0 : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    (heps_le : ε ≤ Density.eps1 P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ) :
    ∃ (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (rho : ℝ → LatticeVec d → ℂ)
      (epsStar KF : ℝ),
      0 < epsStar ∧ 0 ≤ KF
        ∧ (∀ α : Fin d → ℕ, A 0 α = f_in α)
        ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d m,
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              HasDerivAt (fun σ => A σ α k η) (regProfileRhs ε W f0 t (A t) α k η) t)
        ∧ (∀ (t : ℝ) (k : LatticeVec d), rho t k = FieldTrace.densityTrace ε (A t 0) t k)
        ∧ ∀ eps0 : ℝ, 0 < eps0 → eps0 ≤ epsStar →
            SmallData P (fun α => mixedCoeffUncurry (f_in α)) eps0 →
            ∀ T : ℝ, 0 < T →
              ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
                ∀ E : LatticeVec d → ℝ, (∀ k : LatticeVec d, 0 ≤ E k) →
                  (∀ k : LatticeVec d, k ≠ 0 →
                    E k ≤ latticeNorm k * ‖W k‖ * ‖rho t k‖) →
                  ∑' k : {k : LatticeVec d // k ≠ 0},
                      ENNReal.ofReal (Real.exp (2 * lam2
                          * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ s) * E k.1 ^ 2)
                    ≤ ENNReal.ofReal (KF * eps0 ^ 2) := by
  subst hP
  obtain ⟨A, rho, C_HL, K, KF, -, -, hKF0, hAinit, hAeqn, hRho, hepsPos, hmain⟩ :=
    ptwise_density_and_field_bound_of_classes _ publicLDParameters_d_lt_two_floor_m
      publicLDParameters_a_lt_s publicLDParameters_a_lt_threshold hε hε1 hq0 hCW hgam W hW
      hWconj EC IC MD GD hf0conj hinconj hNin heps_le hf0meas
  have hfloor : Nat.floor
      ((publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m) = m := by
    simp only [publicLDParameters_m, Nat.floor_natCast]
  refine ⟨A, rho, _, KF, hepsPos, hKF0, hAinit, ?_, hRho, fun eps0 h0 hle hsd T hT => ?_⟩
  · intro t ht α hα k η
    exact hAeqn t ht α (by rwa [hfloor]) k η
  · exact (hmain eps0 h0 hle (smallDataAt_of_smallData _ IC.hlamhi hsd) T hT).mono
      fun t ht => ht.2

end

end Limit

end LandauDamping
