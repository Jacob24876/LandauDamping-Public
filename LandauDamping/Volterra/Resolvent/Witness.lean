import LandauDamping.Volterra.Resolvent.Reduction

/-!
# Non-vacuity of the resolvent hypothesis bundle (`prop:P10-nonvacuity`)

`eq:P10-witness`. The pair

    K^w(t,k) = β_k·e^{-α_k t},   R^w(t,k) = β_k·e^{(β_k−α_k)t} = |k|^{-1}·e^{-γ|k|t},
    β_k = |k|^{-1},              α_k = |k|^{-1} + γ|k|,

satisfies `ass:P10-resolvent` — decay with `C_R = 1` **and equality**, the resolvent identity
`R = K + R∗K` at every `t ≥ 0` — and is **nondegenerate**: `K^w(t,k) ≠ 0` for every `k ≠ 0`.

## Why the nondegeneracy conjunct is part of the statement (`it:nonvacuity`)

`_formalization/run_acceleration.md` §7 measured that an inhabitation theorem without a
nondegeneracy clause closes nothing: the all-zero datum satisfied P08's 134-field hypothesis
bundle twice. The degeneracy this design is specifically suspected of is
`f⁰ = 0 ⟹ K ≡ 0 ⟹ R ≡ 0`, which inhabits the bundle and collapses `prop:P10-volterra` to the
tautology `ρ̂ = H`. `K^w ≢ 0` is exactly what rules that out, so it is a conjunct of
`nonvacuity` rather than a remark.

## What this does *not* establish

It does **not** show that `K^w` is of the form `def:P10-Kern` for any equilibrium `f⁰` — that is
the Penrose question, and it is filed as `_formalization/deferrals.yaml#MATH-P10-penrose`
together with the search establishing that no such `f⁰` is available in this repository.

## The one computation

`∫_0^t R^w(t−τ,k)K^w(τ,k) dτ = β²e^{-γ|k|t}∫_0^t e^{-βτ}dτ = βe^{-γ|k|t} − βe^{-α t}
= R^w(t,k) − K^w(t,k)`, the exponents collapsing because `α_k − γ|k| = β_k`. The residual is
exactly `0` (sympy-checked); the Lean proof is the fundamental theorem of calculus for
`τ ↦ −e^{-βτ}/β` on `[0,t]`, and everything is real-valued until the last line.
-/

open MeasureTheory CylinderFourier PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra.Resolvent

open LandauDamping

variable {d : ℕ}

/-! ## The witness pair -/

/-- **`eq:P10-witness`, kernel.** `K^w(t,k) = |k|^{-1}·e^{-(|k|^{-1}+γ|k|)t}`. -/
noncomputable def KernW (gamma : ℝ) (t : ℝ) (k : LatticeVec d) : ℂ :=
  (((latticeNorm k)⁻¹
    * Real.exp (-(((latticeNorm k)⁻¹ + gamma * latticeNorm k) * t)) : ℝ) : ℂ)

theorem KernW_def (gamma t : ℝ) (k : LatticeVec d) :
    KernW gamma t k = (((latticeNorm k)⁻¹
      * Real.exp (-(((latticeNorm k)⁻¹ + gamma * latticeNorm k) * t)) : ℝ) : ℂ) := rfl

/-- **`eq:P10-witness`, resolvent.** `R^w(t,k) = |k|^{-1}·e^{-γ|k|t}`, already in the shape
`ass:P10-resolvent`(i) asks for, with `C_R = 1` and equality. -/
noncomputable def ResW (gamma : ℝ) (t : ℝ) (k : LatticeVec d) : ℂ :=
  (((latticeNorm k)⁻¹ * Real.exp (-(gamma * latticeNorm k * t)) : ℝ) : ℂ)

theorem ResW_def (gamma t : ℝ) (k : LatticeVec d) :
    ResW gamma t k
      = (((latticeNorm k)⁻¹ * Real.exp (-(gamma * latticeNorm k * t)) : ℝ) : ℂ) := rfl

/-! ## The scalar identity behind `eq:P10-witness` -/

/-- The whole computation of `prop:P10-nonvacuity`, as a statement about two positive reals
`κ = |k|` and `γ` and nothing else:

`κ^{-1}e^{-γκt} = κ^{-1}e^{-(κ^{-1}+γκ)t} + ∫_0^t κ^{-2}e^{-γκt}e^{-κ^{-1}τ} dτ`.

The integrand is already the *collapsed* product `R^w(t−τ)K^w(τ)`; the collapse
`(β−α)(t−τ) − ατ = −γκt − βτ` is `ResW_mul_KernW` below. Proved by the fundamental theorem of
calculus for the primitive `τ ↦ −e^{-κ^{-1}τ}/κ^{-1}`, valid for every `t ≥ 0`. -/
theorem witness_scalar_ident {kap : ℝ} (hkap : 0 < kap) (gamma : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kap⁻¹ * Real.exp (-(gamma * kap * t))
      = kap⁻¹ * Real.exp (-((kap⁻¹ + gamma * kap) * t))
        + ∫ τ in Set.Ioc (0 : ℝ) t,
            kap⁻¹ * kap⁻¹ * Real.exp (-(gamma * kap * t)) * Real.exp (-(kap⁻¹ * τ)) := by
  have hkne : kap ≠ 0 := ne_of_gt hkap
  have hFTC : (∫ τ in (0 : ℝ)..t, Real.exp (-(kap⁻¹ * τ)))
      = (1 - Real.exp (-(kap⁻¹ * t))) / kap⁻¹ := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun τ : ℝ => -(Real.exp (-(kap⁻¹ * τ)) / kap⁻¹))
          (Real.exp (-(kap⁻¹ * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun τ : ℝ => -(kap⁻¹ * τ)) (-kap⁻¹) x := by
        simpa using ((hasDerivAt_id x).const_mul kap⁻¹).neg
      have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-(kap⁻¹ * τ)))
          (Real.exp (-(kap⁻¹ * x)) * -kap⁻¹) x := (Real.hasDerivAt_exp _).comp x h1
      have h3 := (h2.div_const kap⁻¹).neg
      convert h3 using 1
      field_simp
    have hint : IntervalIntegrable (fun τ : ℝ => Real.exp (-(kap⁻¹ * τ))) volume 0 t := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_zero, neg_zero,
      Real.exp_zero]
    ring
  have hset : (∫ τ in Set.Ioc (0 : ℝ) t,
      kap⁻¹ * kap⁻¹ * Real.exp (-(gamma * kap * t)) * Real.exp (-(kap⁻¹ * τ)))
      = kap⁻¹ * kap⁻¹ * Real.exp (-(gamma * kap * t))
        * ∫ τ in Set.Ioc (0 : ℝ) t, Real.exp (-(kap⁻¹ * τ)) := integral_const_mul _ _
  have hexp : Real.exp (-(gamma * kap * t)) * Real.exp (-(kap⁻¹ * t))
      = Real.exp (-((kap⁻¹ + gamma * kap) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hset, ← intervalIntegral.integral_of_le ht, hFTC, ← hexp]
  field_simp
  ring

/-- The collapse of the witness product: `R^w(t−τ,k)·K^w(τ,k)` is a *product of a function of `t`
and a function of `τ`* — this is what makes the integral elementary, and it is the identity
`(β−α)(t−τ) − ατ = −γ|k|t − βτ`. -/
theorem ResW_mul_KernW (gamma : ℝ) (t τ : ℝ) (k : LatticeVec d) :
    ResW gamma (t - τ) k * KernW gamma τ k
      = (((latticeNorm k)⁻¹ * (latticeNorm k)⁻¹ * Real.exp (-(gamma * latticeNorm k * t))
          * Real.exp (-((latticeNorm k)⁻¹ * τ)) : ℝ) : ℂ) := by
  rw [ResW_def, KernW_def, ← Complex.ofReal_mul]
  congr 1
  have hAB : -(gamma * latticeNorm k * (t - τ))
        + -(((latticeNorm k)⁻¹ + gamma * latticeNorm k) * τ)
      = -(gamma * latticeNorm k * t) + -((latticeNorm k)⁻¹ * τ) := by ring
  calc ((latticeNorm k)⁻¹ * Real.exp (-(gamma * latticeNorm k * (t - τ))))
        * ((latticeNorm k)⁻¹
            * Real.exp (-(((latticeNorm k)⁻¹ + gamma * latticeNorm k) * τ)))
      = (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹
          * (Real.exp (-(gamma * latticeNorm k * (t - τ)))
            * Real.exp (-(((latticeNorm k)⁻¹ + gamma * latticeNorm k) * τ))) := by ring
    _ = (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹
          * Real.exp (-(gamma * latticeNorm k * (t - τ))
            + -(((latticeNorm k)⁻¹ + gamma * latticeNorm k) * τ)) := by rw [Real.exp_add]
    _ = (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹
          * Real.exp (-(gamma * latticeNorm k * t) + -((latticeNorm k)⁻¹ * τ)) := by rw [hAB]
    _ = (latticeNorm k)⁻¹ * (latticeNorm k)⁻¹ * Real.exp (-(gamma * latticeNorm k * t))
          * Real.exp (-((latticeNorm k)⁻¹ * τ)) := by rw [Real.exp_add]; ring

/-- The resolvent identity for the witness pair, at **every** `t ≥ 0` (the a.e. form of
`ass:P10-resolvent`(ii) is weaker). -/
theorem ResW_ident_apply (gamma : ℝ) {k : LatticeVec d} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ResW gamma t k = KernW gamma t k
      + ∫ τ in Set.Ioc (0 : ℝ) t, ResW gamma (t - τ) k * KernW gamma τ k := by
  have hκ1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hκpos : (0 : ℝ) < latticeNorm k := by linarith
  simp_rw [ResW_mul_KernW gamma t]
  rw [integral_complex_ofReal, ResW_def, KernW_def, ← Complex.ofReal_add]
  exact_mod_cast witness_scalar_ident hκpos gamma ht

/-! ## `prop:P10-nonvacuity` -/

/-- **`prop:P10-nonvacuity`.** For every `γ > 0` the pair `(K^w, R^w)` of `eq:P10-witness`
inhabits the hypothesis bundle of `thm:P10-resolvent-bound` / `prop:P10-volterra`:

1. `ResDecay R^w 1 γ` — `ass:P10-resolvent`(i) with `C_R = 1`, and with **equality**;
2. `ResIdent K^w R^w` — `ass:P10-resolvent`(ii);
3. `K^w(t,k) ≠ 0` for every `t` and every `k ≠ 0` — the **nondegeneracy** conjunct.

Regime: every `d` (including `d = 0`, where the punctured lattice is empty and (1)–(3) are
vacuously true, so nothing is claimed falsely), every `γ > 0`, every real `t`. `hg` is not used
by (1) or (3) — those hold for every real `γ` — and is retained because `ass:P10-resolvent` and
`eq:P10-Cres` both require it. -/
theorem nonvacuity (gamma : ℝ) (_hg : 0 < gamma) :
    ResDecay (ResW (d := d) gamma) 1 gamma ∧ ResIdent (KernW (d := d) gamma) (ResW gamma)
      ∧ ∀ (t : ℝ) (k : LatticeVec d), k ≠ 0 → KernW gamma t k ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _hk t _ht
    rw [ResW_def, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (latticeNorm_nonneg k))
        (Real.exp_pos _).le), one_mul]
  · intro k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ResW_ident_apply gamma hk (le_of_lt (Set.mem_Ioi.mp ht))
  · intro t k hk
    have hκpos : (0 : ℝ) < latticeNorm k := by linarith [one_le_latticeNorm hk]
    rw [KernW_def]
    exact Complex.ofReal_ne_zero.mpr
      (ne_of_gt (mul_pos (inv_pos.mpr hκpos) (Real.exp_pos _)))

end Volterra.Resolvent
