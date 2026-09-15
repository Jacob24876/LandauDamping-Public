import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SigmaDeriv
import LandauDamping.Gevrey.Nonlinear.Witness.Nondegeneracy

/-!
# P08 Stage C, slice S13c — the `𝒮ⁱⁿ` coefficient does not vanish

`witness_nondegenerate` (`Witness.lean`) proves ten clauses about the exhibited datum by the
nonvanishing calculus: at the isolated mode every factor is either nowhere zero, a nonzero
constant, affine in the frequency, or the velocity monomial `v^γ`, and `exists_ne_zero_of_perturb`
puts them all on one point.  **`TinB β γ` is the one object that route does not reach**, and this
module is what reaches it.

*(That calculus was `Witness/Nonvanishing.lean` until 2026-08-09; its general-purpose half is now
`AnalysisBase/HarmonicAnalysis/GaussProfileNonvanishing.lean`, promoted unchanged under register
entry `PROM-P08-base`, and `Witness/Nonvanishing.lean` keeps the packet-level half. Every name is
the same, so nothing in this module changed.)*

## Why it is different, and what actually closes it

`T_{∂^β σ_ε} u_γ` carries **two** frequency-side factors with unknown zero sets — `∂^β_η σ_ε(k,η)`
against `∂^γ_η` of the base Gaussian.  The velocity-side reading that handles every other `v^γ`
here does not survive, because `sepsSymbol` is a Fourier-side multiplier and multiplication by it
is a convolution on the velocity side.  So one of the two factors has to be controlled *along a
line*, which is exactly what `exists_ne_zero_of_perturb` asks for.

The factor that can be is `∂^β_η σ_ε`, and it can be because slice 3b already computed it in closed
form: `GaussianSymbol.euclidCoordDerivFamily_sepsSymbol`
(`Base/FieldTrace/FiberSobolev/SymbolDeriv/SigmaDeriv.lean`) says

    ∂^β_η σ_ε(k,η) = (−1)^{|β|} ε^{|β|} e^{−ε²(1+|k|²)} · H_β(εη) · e^{−|εη|²},

with `H_β(y) = ∏_j h_{β_j}(y_j)` the product form of
`Base/FieldTrace/FiberSobolev/SymbolDeriv/Hermite.lean`.  Every factor
but `H_β` is a nonvanishing exponential or a power of `ε`, so the whole question is whether the
**polynomial** `h_n` vanishes — and `h_n` has degree `n` with leading coefficient `2^n`, so it does
not vanish identically, and its restriction to any line `r ↦ a + rε` (`ε ≠ 0`) has finitely many
roots.  That is the whole argument: no root counting in `d` variables, no density statement, and
no bridge to Mathlib's `Polynomial.hermite`.

**`ε ≠ 0` is necessary and is spent here**: at `ε = 0` the symbol `σ_ε` is identically `1`, so
`∂^β_η σ_ε ≡ 0` for every `β ≠ 0` and the `𝒮ⁱⁿ` coefficient is genuinely zero.  It is the same
hypothesis `witSepsLg_elt_ne_witLg_elt` spends, and `witnessMainData` does **not** carry it.

## Where `h_n ≠ 0` lives

`natDegree_hermiteP_le`, `coeff_hermiteP_self` and `hermiteP_ne_zero` are stated in
`LandauDamping.Nonlinear` rather than beside `hermiteP` itself, which since 2026-08-10 is
`Hermite.hermiteP` in `Base/FieldTrace/FiberSobolev/SymbolDeriv/Hermite.lean`
(`PROM-P08-sigmaderiv`).  That module is about the *bounds* `κ_β` of `eq:P08-Sigma` and sits under
the whole P08 tree, while the degree of `h_n` is used by nothing but this nondegeneracy, so they
stayed.  Moving them there later is a file move **plus** a namespace rename to `Hermite`, not a
file move alone; nothing outside this file cites them.

## Regime

Every `d`, every `τ > 0`, every mode set element, every `β` and `γ` — **including `β = 0`** — and
every `σ`, `lam`, `t`; `0 ≤ s < 2` is the datum's own range and `ε ≠ 0` is this module's only
hypothesis.  The `𝒮ⁱⁿ` clause of `witness_nondegenerate` quantifies `β` over
`(Finset.Iic α).erase 0`; the statements here need no such restriction, which is strictly stronger.
-/

open MeasureTheory CylinderFourier FieldTrace CoordSobolev Hermite GaussianSymbol
open scoped ComplexConjugate CylinderFourier SchwartzMap

noncomputable section

namespace LandauDamping.Nonlinear

/-! ## `h_n` is a nonzero polynomial, by its leading coefficient -/

/-- `h_n` has degree at most `n`.  Induction on the recursion `h_{n+1} = 2X h_n − h_n'`: the first
summand gains one degree and the second loses one. -/
theorem natDegree_hermiteP_le (n : ℕ) : (hermiteP n).natDegree ≤ n := by
  induction n with
  | zero => simp [hermiteP]
  | succ n ih =>
    rw [hermiteP_succ]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have h2X : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_mul_le) ?_
        simp
      have hmul := Polynomial.natDegree_mul_le
        (p := (2 * Polynomial.X : Polynomial ℝ)) (q := hermiteP n)
      omega
    · have hder := Polynomial.natDegree_derivative_le (hermiteP n)
      omega

/-- **The leading coefficient of `h_n` is `2^n`.**  With `natDegree_hermiteP_le` this pins the
degree at exactly `n`; all that is used downstream is that the coefficient is nonzero. -/
theorem coeff_hermiteP_self (n : ℕ) : (hermiteP n).coeff n = 2 ^ n := by
  induction n with
  | zero => simp [hermiteP]
  | succ n ih =>
    have h2 : (Polynomial.C (2 : ℝ)) = 2 := map_ofNat Polynomial.C 2
    have hC2 : (2 : Polynomial ℝ) * Polynomial.X * hermiteP n
        = Polynomial.C 2 * (Polynomial.X * hermiteP n) := by
      rw [h2, mul_assoc]
    have hlead : ((2 : Polynomial ℝ) * Polynomial.X * hermiteP n).coeff (n + 1)
        = 2 * (hermiteP n).coeff n := by
      rw [hC2, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have hzero : (hermiteP n).coeff (n + 1 + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_hermiteP_le n) (by omega))
    have hder : (Polynomial.derivative (hermiteP n)).coeff (n + 1) = 0 := by
      rw [Polynomial.coeff_derivative, hzero, zero_mul]
    rw [hermiteP_succ, Polynomial.coeff_sub, hlead, hder, ih]
    ring

/-- **`h_n ≠ 0` as a polynomial** — by an explicit coefficient, with no root counting.  This is the
single fact the `𝒮ⁱⁿ` clause needs from the Hermite family. -/
theorem hermiteP_ne_zero (n : ℕ) : hermiteP n ≠ 0 := by
  intro hcon
  have h := coeff_hermiteP_self n
  rw [hcon, Polynomial.coeff_zero] at h
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  exact hpos.ne h

end LandauDamping.Nonlinear

namespace LandauDamping.Nonlinear.Witness

variable {d : ℕ}

/-! ## Avoiding a finite set along the perturbation line -/

/-- **A nonzero polynomial has finitely many roots on a nondegenerate line.**  The line
`r ↦ a + rc` is injective for `c ≠ 0`, so the root set pulls back to a finite set. -/
theorem finite_setOf_eval_affine_eq_zero {p : Polynomial ℝ} (hp : p ≠ 0) (a : ℝ) {c : ℝ}
    (hc : c ≠ 0) : {r : ℝ | p.eval (a + r * c) = 0}.Finite := by
  have hroot : {x : ℝ | p.IsRoot x}.Finite := Polynomial.finite_setOf_isRoot hp
  have hinj : Function.Injective (fun r : ℝ => a + r * c) := by
    intro r₁ r₂ hr
    have hr' : r₁ * c = r₂ * c := by simpa only [add_right_inj] using hr
    exact mul_right_cancel₀ hc hr'
  have hpre : {r : ℝ | p.eval (a + r * c) = 0}
      = (fun r : ℝ => a + r * c) ⁻¹' {x : ℝ | p.IsRoot x} := rfl
  rw [hpre]
  exact Set.Finite.preimage hinj.injOn hroot

/-- The punctured line eventually avoids any finite set — `eventually_ne_nhdsNE` one value at a
time, gathered by `Set.Finite.eventually_all`. -/
theorem eventually_notMem_of_finite {S : Set ℝ} (hS : S.Finite) :
    ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, r ∉ S := by
  have hall : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, ∀ x ∈ S, r ≠ x :=
    (Set.Finite.eventually_all hS).2 fun x _ => eventually_ne_nhdsNE x
  filter_upwards [hall] with r hr hmem
  exact hr r hmem rfl

/-! ## The line the two Gaussian factors are separated along -/

/-- **The all-ones frequency direction.**  Perturbing along it moves *every* coordinate, so each
one-variable Hermite factor of `H_β` becomes a nonzero polynomial in the radial parameter; a
coordinate direction would leave the other factors pinned at an unknown value. -/
def onesFreq (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1 : ℝ))

@[simp] theorem onesFreq_apply (d : ℕ) (j : Fin d) : onesFreq d j = 1 := rfl

/-- **`H_β` is eventually nonzero along the punctured all-ones line.**  `H_β` factorizes over
coordinates, each factor is `h_{β_j}` evaluated on an injective affine reparametrisation of `r`,
and `hermiteP_ne_zero` makes each of those a nonzero polynomial in `r`. -/
theorem eventually_hermitePoly_line_ne_zero {ε : ℝ} (hε : ε ≠ 0) (β : Fin d → ℕ)
    (η₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      hermitePoly β (ε • (η₀ + r • onesFreq d)) ≠ 0 := by
  classical
  have hfin : (⋃ j : Fin d, {r : ℝ | (hermiteP (β j)).eval (ε * η₀ j + r * ε) = 0}).Finite :=
    Set.finite_iUnion fun j =>
      finite_setOf_eval_affine_eq_zero (hermiteP_ne_zero (β j)) (ε * η₀ j) hε
  filter_upwards [eventually_notMem_of_finite hfin] with r hr
  rw [hermitePoly]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  have hcoord : (ε • (η₀ + r • onesFreq d)) j = ε * η₀ j + r * ε := by
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, onesFreq_apply, mul_one]
    ring
  rw [hcoord]
  intro hcon
  exact hr (Set.mem_iUnion.mpr ⟨j, hcon⟩)

/-- **`∂^β_η σ_ε(k, ·)` is eventually nonzero along the punctured all-ones line.**  This is
`eq:P08-sigma-chain` read for nonvanishing rather than for a bound: every factor of the closed form
but `H_β` is an exponential or a power of `ε`.

**`ε ≠ 0` is exactly where the clause could fail** — at `ε = 0` the symbol is `1` and every
`β ≠ 0` derivative of it vanishes identically. -/
theorem eventually_sepsDerivSymbol_line_ne_zero {ε : ℝ} (hε : ε ≠ 0) (β : Fin d → ℕ)
    (k : Fin d → ℤ) (η₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      sepsDerivSymbol ε β k (η₀ + r • onesFreq d) ≠ 0 := by
  filter_upwards [eventually_hermitePoly_line_ne_zero (d := d) hε β η₀] with r hr
  rw [sepsDerivSymbol_apply, euclidCoordDerivFamily_sepsSymbol]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hr) ?_
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ hε
  · exact (Real.exp_pos _).ne'
  · exact (Real.exp_pos _).ne'

/-! ## The `𝒮ⁱⁿ` object of the datum -/

/-- `u_γ = v^γ f_ε(t)` is nonzero at every mode of the profile set, read on the velocity side where
`v^γ` is a monomial and not a derivative. -/
theorem toVel_witUu_ne_zero {τ : ℝ} (hτ : 0 < τ) (ℓ₀ k : Fin d → ℤ) (hk : k ∈ witS ℓ₀)
    (γ : Fin d → ℕ) : ((witUu τ ℓ₀ γ).Φ k).toVel hτ ≠ 0 := by
  rw [witUu, Packet.velMul_Φ]
  exact GaussProfile.toVel_monomialMul_ne_zero hτ γ
    (GaussProfile.toVel_ne_zero_of_toSchwartz_apply hτ _
      (toSchwartz_witBase_ne_zero hτ ℓ₀ k hk 0))

/-- The frequency-side form: `u_γ`'s profile is nonzero *somewhere*.  It is **not** nonzero at the
origin for `γ ≠ 0`, which is why this is an existence statement. -/
theorem exists_toSchwartz_witUu_ne_zero {τ : ℝ} (hτ : 0 < τ) (ℓ₀ k : Fin d → ℤ)
    (hk : k ∈ witS ℓ₀) (γ : Fin d → ℕ) :
    ∃ η : EuclideanSpace ℝ (Fin d), ((witUu τ ℓ₀ γ).Φ k).toSchwartz hτ η ≠ 0 :=
  GaussProfile.exists_toSchwartz_ne_zero hτ _ (toVel_witUu_ne_zero hτ ℓ₀ k hk γ)

/-- **The two frequency-side factors are simultaneously nonzero.**  The profile factor is nonzero
at some point by the velocity-side reading; the symbol factor is nonzero along the all-ones line
through it; `exists_ne_zero_of_perturb` meets them. -/
theorem exists_toSchwartz_witTin_ne_zero {τ : ℝ} (hτ : 0 < τ) {ε : ℝ} (hε : ε ≠ 0)
    (ℓ₀ k : Fin d → ℤ) (hk : k ∈ witS ℓ₀) (β γ : Fin d → ℕ) :
    ∃ η : EuclideanSpace ℝ (Fin d), ((witTin τ ε ℓ₀ β γ).Φ k).toSchwartz hτ η ≠ 0 := by
  obtain ⟨η₀, hη₀⟩ := exists_toSchwartz_witUu_ne_zero hτ ℓ₀ k hk γ
  have hq : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      witSepsDerivSym ε β k (η₀ + r • onesFreq d) ≠ 0 := by
    filter_upwards [eventually_sepsDerivSymbol_line_ne_zero hε β k η₀] with r hr
    exact Complex.ofReal_ne_zero.mpr hr
  obtain ⟨η, hqη, huη⟩ :=
    exists_ne_zero_of_perturb
      (u := fun ζ : EuclideanSpace ℝ (Fin d) => ((witUu τ ℓ₀ γ).Φ k).toSchwartz hτ ζ)
      (q := fun ζ : EuclideanSpace ℝ (Fin d) => witSepsDerivSym ε β k ζ)
      (((witUu τ ℓ₀ γ).Φ k).toSchwartz hτ).continuous hη₀ (onesFreq d) hq
  refine ⟨η, ?_⟩
  rw [witTin, Packet.mulSymbol_Φ, GaussProfile.mulTemperate_toSchwartz_apply]
  exact mul_ne_zero hqη huη

/-- **`B T_{∂^β σ_ε} u_γ ≠ 0`: the `𝒮ⁱⁿ` term of `eq:P08-decomp` has content at the datum.**

This is the eleventh and last clause of the approved blueprint's V62, and the one whose coefficient
is a product of two frequency-side derivatives of Gaussians.

Regime: every `d`, every `τ > 0`, `0 ≤ s < 2`, every `σ`, `lam`, `ℓ₀`, and **every `β` and `γ`,
`β = 0` included**; `ε ≠ 0` is the one hypothesis, and it is necessary. -/
theorem witTinB_elt_ne_zero {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    {ε : ℝ} (hε : ε ≠ 0) (σ lam : ℝ) (ℓ₀ : Fin d → ℤ) (β γ : Fin d → ℕ) :
    (witTinB hτ hs0 hs2 ε σ lam ℓ₀ β γ).elt (half_pos hτ) ≠ 0 := by
  obtain ⟨η, hη⟩ := exists_toSchwartz_witTin_ne_zero hτ hε ℓ₀ ℓ₀ (self_mem_witS ℓ₀) β γ
  refine Packet.elt_ne_zero_of_toSchwartz (half_pos hτ) _ ℓ₀ (η := η) ?_
  rw [witTinB, Packet.weight_Φ, GaussProfile.weight_toSchwartz_apply]
  exact mul_ne_zero
    (by simpa using (sobolevGevreyWeight_pos (σ + 1) lam s ℓ₀ η).ne') hη

end LandauDamping.Nonlinear.Witness

end
