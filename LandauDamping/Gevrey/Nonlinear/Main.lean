import Mathlib
import LandauDamping.Gevrey.Nonlinear.Main.Assembly
import LandauDamping.Gevrey.Nonlinear.Main.Terms

/-!
# P08 slice 11f — `thm:P08-main` (`eq:P08-main`) and `cor:P08-verbatim`

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `thm:P08-main` and `cor:P08-verbatim`.

    (2π)^d |∑_{|α| ≤ m} 𝒯_α|
      ≤ C_♯·⟨t⟩²·‖Aρ_ε(t)‖·∑_{|β| ≤ m}‖F_β‖² + C_♭·λ·⟨t⟩^{2−κ}·‖Aρ_ε(t)‖·𝖣(t) ,

`κ = σ − q`, with `C_♯ = N_m²Γ_m²(M₁ + PΩ_m)` and `C_♭ = N_m²Γ_m²M₂` exactly as
`Nonlinear/Constants.lean` defines them.

## Read this first: what is proved, and what it is conditional on

**`nonlinear_commutator_estimate` is a real theorem with a real proof; its hypothesis bundle is
satisfied by an exhibited datum; and that datum is not `f_ε(t)`.** All three are true and none may
be dropped.

⚠️ **Correction, 2026-08-09.** This paragraph read "*and no datum in either repository satisfies
its hypothesis bundle*", and the conditional half below read "**Nothing jointly exhibits those at
one profile**". Both were true when written and both are now false:
`Nonlinear.Witness.witnessMainData` (`Gevrey/Nonlinear/Witness.lean`) is a term of
`Nonlinear.MainData`, and `Nonlinear.Witness.witness_nondegenerate` rules out the all-zero datum
at the same time. What survives is the *third* clause, which is a different and weaker caveat: the
witness is a finite-mode Gaussian packet, not a solution of the regularized Vlasov–Poisson system.

*The theorem half.* Every constant is `eq:P08-Csharp`'s, character for character; the parameters
`(s, σ, C_W, γ_W, λ, ε, t)` are **free reals**; the proof is `prop:P08-decomp` composed with
`cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S`, summed over `{|α| ≤ m}` by `eq:P08-D1`. Nothing is
axiomatized and nothing is assumed about the size of anything.

*The conditional half.* The estimate is proved for any datum satisfying `Nonlinear.MainData`, which
is `prop:P08-decomp`'s hypothesis bundle plus what items 66, 72 and 73 add — the naming equations,
the `S_ε` and `∂^β_η σ_ε` coefficient relations, `ass:P08-S` as `ProfileSliceRegular`, the four
drift gates of `lem:P08-drift`, realness of the lift, and a descent map identified at `B w_α` and
`L B w_α`. `MATH-P08-decomp-nonvacuity` recorded, through this module, that nothing jointly
exhibited those at one profile and that the bundle was satisfiable by the all-zero datum, and
demanded that it be closed by an exhibited witness with a nondegeneracy conclusion or not at all.
**It was closed that way on 2026-08-09.** `Nonlinear.Witness.witnessMainData` inhabits the bundle
at `0 < d`, `0 ≤ s < 2`, `0 < τ`, with `lam`, `σ`, `ε`, `m`, `t` and the field mode `ℓ₀` free;
`witness_nondegenerate` proves eleven nondegeneracy conjuncts, the load-bearing one being
`BLw α ≠ LBW α` (the commutator of `eq:P08-decomp` is not forced to zero); and
`Nonlinear.Witness.witness_main_estimate` is this theorem read at that datum, on `0 < s < 1`,
which lies strictly inside the witness's range. Not proved: that the *pairing*
`𝒞 = ⟪B w_α, [B,L] w_α⟫` is nonzero (`MATH-P08-witness-calC-nonzero`).

So: **`thm:P08-main` is stated and proved and its bundle is inhabited; P08's headline is still not
established for `f_ε(t)`.** A citation of this declaration must carry the bundle with it
(`MATH-P08-main-conditional`).

## Six side conditions plus `0 < ε` — and what is absent

`0 < s`, `s < 1`, `q ≤ σ`, `0 ≤ λ`, `0 < C_W`, `1 ≤ γ_W`, plus `0 < ε` and `0 ≤ t`. All are inside
`ass:P08-params`, `ass:P08-W`, `def:P08-Seps` and `ass:P08-R`. (The approved blueprint's
enumeration said "exactly five" and omitted `0 ≤ λ` and `0 < ε`; both are needed —
`abs_inner_commutator_le` and `trilinear_T0` take the first, items 31/37 the second — and neither
is a forbidden parameter.)

**There is no `LDParameters` anywhere on this path.** Hence no `s > 1/3`, no `s < s_*`, **no
`m > d/2`**, no `b > 6`, no `σ > b + d + 10`, no `0 < a < 1`, no Penrose condition, no smallness
hypothesis, no property of `ϑ_ε`, and no (T). That is `rem:P08-unused` realized at type level, and
it is the reason `\formal` item 9 exists.

`hWre` and `hWev` are threaded and **not used in the proof**: they are what makes `MainData`'s
`hEfield` satisfiable at all, since `lem:P08-drift`'s field is real by type while `Ê_ε(t,·)` is
only real when `Ŵ` is real and even (`lem:P08-real`(ii)). Register: `MATH-P08-Wreal`, whose trigger
names exactly this second consumer.

## `(2π)^d` on the left

Inherited verbatim from `abs_inner_commutator_le`: the repository's `CylinderL2` pairing is the
mass-one-torus inner product while `eq:P08-plancherel` and `eq:P08-normnotation` are
source-normalized, and `plancherel_inner_sourceNormalized` is the conversion. Both sides of the
display are in one normalization, so no constant is hidden. **Audit 6's caveat travels with it:**
that lemma carries `(2π)^n`, and the `d` here is right only because P08 runs at `n = d`.

## `𝖣(t)` is real, and its finiteness is in conclusion position

`eq:P08-Dfunctional` is `[0,∞]`-valued and `rem:P08-R-is-rhs` lets `thm:P08-main` hold vacuously
with `𝖣(t) = +∞`. The Lean `𝖣(t)` is the real functional `sumMixedL2Sq`, and that is **forced, not
chosen**: `abs_inner_commutator_le` already requires `hmemD`/`hsumD` at `w_α`, which this theorem
can only get from `𝖣(t) < ∞` at `f`. Every finiteness the `[0,∞]` reading would permit to be `+∞`
is therefore hypothesized and re-exported as a conjunct of the conclusion, so nothing can satisfy
the bound through `toReal ⊤ = 0` or a non-summable real `tsum`. `MATH-P08-sumMixedL2Sq-real`.

## `prop:P08-verbatim` is not stated, here or anywhere

`cor:P08-verbatim` takes the absorption hypothesis (D) **explicitly**, and `dotlam_neg` is a free
real rather than `−deriv (lam P) t`, so the corollary imports neither P01's `λ` nor
`LDParameters`. The unconditional `prop:P08-verbatim` is **false at `t = 0`**
(`prop:P08-t0-failure`); `\formal` item 8 forbids stating it and gate G5-A refused formalizing the
counterexample.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `thm:P08-main` (`eq:P08-main`,
`eq:P08-Csharp`, `eq:P08-M`, `eq:P08-Omega`, `eq:P08-D1`) and `cor:P08-verbatim` (`eq:P08-D` as a
hypothesis, `eq:P08-verbatim-proved`).
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace MultiIndex Geometry CoordSobolev RegularizedVP
open LandauDamping.Background
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The per-`α` bound, assembled -/

/-- **The per-multi-index bound of `thm:P08-main`'s Step 4.**

    (2π)^d|𝒯_α| ≤ Γ_m²(M₁ + PΩ_m)⟨t⟩²‖Aρ_ε(t)‖𝖤(t)² + Γ_m²M₂λ⟨t⟩^{2−κ}‖Aρ_ε(t)‖𝖣₁(t)² .

`prop:P08-decomp` supplies the identity, `cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S` the four
bounds, and `abs_T_le_of_terms` the arithmetic (triangle inequality, `⟨t⟩ ≤ ⟨t⟩²` once, and the
comparison with `eq:P08-Omega`'s defining maximum).

The only work here is turning `cor:P08-maincomm`'s carrier norms `‖B ŵ_α‖` and `‖⟨·⟩^{s/2}B ŵ_α‖`
into `Γ_m·𝖤(t)` and `Γ_m·𝖣₁(t)` by `lem:P08-vSeps-norm` — which is where `Γ_m` enters squared and
where `eq:P08-Csharp`'s `Γ_m²` comes from. -/
theorem abs_T_le_of_mainData {m : ℕ} {ε σ lam s C_W γW t : ℝ} (hε : 0 < ε)
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (ht : 0 ≤ t)
    (D : MainData d m ε σ lam s t)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖D.W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d m) :
    (2 * Real.pi) ^ d * ‖calT (D.Buu α) (D.BvaSepsLg α)‖
      ≤ GammaConst d m ^ 2 * (M1 d s σ C_W + Pconst d s σ C_W * OmegaConst d m)
            * jbr t ^ 2 * streamNormA σ lam s t D.rho * Efun m σ lam s D.f ^ 2
        + GammaConst d m ^ 2 * M2 d s σ C_W * lam
            * jbr t ^ (2 - (σ - (qOrder d : ℝ))) * streamNormA σ lam s t D.rho
            * Dfun1 m σ lam s D.f ^ 2 := by
  classical
  have hσ : (0 : ℝ) ≤ σ := le_trans (Nat.cast_nonneg _) hσq
  have hA : (0 : ℝ) ≤ streamNormA σ lam s t D.rho := streamNormA_nonneg _ _ _ _ _
  have hjb : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  have hΓ : (0 : ℝ) ≤ GammaConst d m := (GammaConst_pos d m).le
  have hM1 : (0 : ℝ) ≤ M1 d s σ C_W := (M1_pos hs0 hσ hC_W).le
  have hM2 : (0 : ℝ) ≤ M2 d s σ C_W := (M2_pos hs0 hσ hC_W).le
  obtain ⟨-, -, -, hC0⟩ := D.abs_C_le hε hσq hs0 hs1 hlam hC_W hγW S ht hW hα
  obtain ⟨-, -, hEle⟩ := D.memLp_summable_mixedL2_ww_E hε hα
  obtain ⟨-, -, hDle⟩ := D.memLp_summable_mixedL2_ww_D hε hα
  -- ▸ `lem:P08-vSeps-norm` squared, at the two weights
  have hXsq : mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
        (srcCoeffIntegral d d (D.ww α))) ^ 2
      ≤ GammaConst d m ^ 2 * Efun m σ lam s D.f ^ 2 := by
    have h := mul_self_le_mul_self (mixedL2_nonneg _) hEle
    nlinarith [h]
  have hYsq : mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
        (srcCoeffIntegral d d (D.ww α))) ^ 2
      ≤ GammaConst d m ^ 2 * Dfun1 m σ lam s D.f ^ 2 := by
    have h := mul_self_le_mul_self (mixedL2_nonneg _) hDle
    nlinarith [h]
  have hc1 : (0 : ℝ) ≤ M1 d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t D.rho :=
    mul_nonneg (mul_nonneg hM1 (pow_nonneg hjb 2)) hA
  have hc2 : (0 : ℝ) ≤ M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
      * streamNormA σ lam s t D.rho :=
    mul_nonneg (mul_nonneg (mul_nonneg hM2 hlam) (Real.rpow_nonneg hjb _)) hA
  have hC : (2 * Real.pi) ^ d * ‖calC (D.BW α) (D.BLw α) (D.LBW α)‖
      ≤ GammaConst d m ^ 2 * (M1 d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t D.rho
            * Efun m σ lam s D.f ^ 2
          + M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
            * streamNormA σ lam s t D.rho * Dfun1 m σ lam s D.f ^ 2) := by
    refine le_trans hC0 (le_trans (add_le_add (mul_le_mul_of_nonneg_left hXsq hc1)
      (mul_le_mul_of_nonneg_left hYsq hc2)) (le_of_eq (by ring)))
  exact abs_T_le_of_terms s σ C_W lam t ((2 * Real.pi) ^ d) hC_W.le (by positivity) α
    (mem_multiIndexLeDeg.mp hα) (streamNormA σ lam s t D.rho) (Efun m σ lam s D.f)
    (Dfun1 m σ lam s D.f) hA _ _ _ _ _ (D.decomposition_eq hα) hC
    (D.abs_V_le' hε hσq hs0 hs1 hlam hC_W hγW S ht hW hα)
    (D.abs_Sin_le' hε hσq hs0 hs1 hlam hC_W hγW S ht hW hα)
    (D.abs_Sout_le' hε hσq hs0 hs1 hlam hC_W hγW S ht hW hα)

/-! ## Item 74 — `thm:P08-main` (`eq:P08-main`) -/

set_option linter.unusedVariables false in
/-- **Item 74 — `thm:P08-main` (`eq:P08-main`).**

    (2π)^d|∑_{|α| ≤ m}𝒯_α|
      ≤ C_♯⟨t⟩²‖Aρ_ε(t)‖∑_{|β| ≤ m}‖F_β‖² + C_♭λ⟨t⟩^{2−κ}‖Aρ_ε(t)‖𝖣(t) ,

with `C_♯ = N_m²Γ_m²(M₁ + PΩ_m)` and `C_♭ = N_m²Γ_m²M₂` — `N_m` squared, once as the cardinality
of `{|α| ≤ m}` and once through `eq:P08-D1`'s Cauchy–Schwarz.

**Conditional on `MainData`**, and on nothing else about the profile: see the module docstring for
both halves of that sentence, which must always be stated together. The first three conjuncts are
the finiteness clauses `§4`'s carrier decision puts in conclusion position; the fourth is
`eq:P08-main`.

Proof: `abs_T_le_of_mainData` per multi-index, then `sum_abs_T_le_of_perAlpha` (Step 5).

`hWre`/`hWev` are threaded and unused — they are what makes `MainData.hEfield` satisfiable
(`MATH-P08-Wreal`); see the module docstring.

Regime: `ass:P08-params`, `ass:P08-W`, `0 < ε`, `0 ≤ t`, and the bundle. **No `LDParameters`.** -/
theorem nonlinear_commutator_estimate {m : ℕ} {ε σ lam s C_W γW t : ℝ} (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (ht : 0 ≤ t) (S : PacketCFourier d)
    (D : MainData d m ε σ lam s t)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖D.W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (hWre : ∀ l : Fin d → ℤ, (D.W l).im = 0)
    (hWev : ∀ l : Fin d → ℤ, D.W (-l) = D.W l) :
    ennStreamNormA σ lam s t D.rho ≠ ⊤
      ∧ (∀ α ∈ multiIndexLeDeg d m,
          ennMixedL2 (ennGevreyMajorant (σ + 1) lam s
            (srcCoeffIntegral d d (D.ww α))) ≠ ⊤)
      ∧ (∀ α ∈ multiIndexLeDeg d m,
          ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s
            (srcCoeffIntegral d d (D.ww α))) ≠ ⊤)
      ∧ (2 * Real.pi) ^ d
            * ‖∑ α ∈ multiIndexLeDeg d m, calT (D.Buu α) (D.BvaSepsLg α)‖
        ≤ Csharp d m s σ C_W * jbr t ^ 2 * streamNormA σ lam s t D.rho
              * Fsq m σ lam s D.f
            + Cflat d m s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
              * streamNormA σ lam s t D.rho * Dfun m σ lam s D.f := by
  classical
  have hσ : (0 : ℝ) ≤ σ := le_trans (Nat.cast_nonneg _) hσq
  refine ⟨(ennStreamNormA_ne_top_and_eq σ lam s t D.rho D.hrho).1,
    fun α hα => (D.abs_C_le hε hσq hs0 hs1 hlam hC_W hγW S ht hW hα).2.1,
    fun α hα => (D.abs_C_le hε hσq hs0 hs1 hlam hC_W hγW S ht hW hα).2.2.1, ?_⟩
  exact sum_abs_T_le_of_perAlpha hs0 hσ hC_W hlam (by positivity)
    (streamNormA σ lam s t D.rho) (streamNormA_nonneg _ _ _ _ _) D.f
    (fun α => calT (D.Buu α) (D.BvaSepsLg α))
    (fun α hα => abs_T_le_of_mainData hε hσq hs0 hs1 hlam hC_W hγW S ht D hW hα)

/-! ## Item 75 — `cor:P08-verbatim` (`eq:P08-verbatim-proved`) -/

set_option linter.unusedVariables false in
/-- **Item 75 — `cor:P08-verbatim` (`eq:P08-verbatim-proved`).**  With the absorption hypothesis
(D) of `eq:P08-D` in force,

    (2π)^d|∑_{|α| ≤ m}𝒯_α| ≤ C_♯⟨t⟩²‖Aρ_ε(t)‖∑_{|β| ≤ m}‖F_β‖² + ½·(−λ̇)·𝖣(t) .

⚠️ **(D) is an explicit hypothesis and is not discharged** (`\formal` item 8), and `dotlam_neg` is
a **free real**, not `−deriv (lam P) t`.  So this corollary imports neither P01's `λ` nor
`LDParameters`, and the unconditional `prop:P08-verbatim` — which is **false at `t = 0`**
(`prop:P08-t0-failure`) — is not stated here or anywhere in the repository.

Proof: `thm:P08-main`, then (D) multiplied by `𝖣(t) ≥ 0`.  The only thing spent beyond item 74 is
`Dfun_nonneg`.

Regime: item 74's, plus (D). -/
theorem nonlinear_commutator_estimate_absorbed {m : ℕ} {ε σ lam s C_W γW t : ℝ} (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (ht : 0 ≤ t) (S : PacketCFourier d)
    (D : MainData d m ε σ lam s t)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖D.W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (hWre : ∀ l : Fin d → ℤ, (D.W l).im = 0)
    (hWev : ∀ l : Fin d → ℤ, D.W (-l) = D.W l) (dotlam_neg : ℝ)
    (hD : Cflat d m s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
          * streamNormA σ lam s t D.rho ≤ (1 / 2) * dotlam_neg) :
    (2 * Real.pi) ^ d
          * ‖∑ α ∈ multiIndexLeDeg d m, calT (D.Buu α) (D.BvaSepsLg α)‖
      ≤ Csharp d m s σ C_W * jbr t ^ 2 * streamNormA σ lam s t D.rho * Fsq m σ lam s D.f
          + (1 / 2) * dotlam_neg * Dfun m σ lam s D.f := by
  obtain ⟨-, -, -, hmain⟩ :=
    nonlinear_commutator_estimate hε hs0 hs1 hσq hlam hC_W hγW ht S D hW hWre hWev
  have habs := mul_le_mul_of_nonneg_right hD (Dfun_nonneg m σ lam s D.f)
  linarith

end

end LandauDamping.Nonlinear
