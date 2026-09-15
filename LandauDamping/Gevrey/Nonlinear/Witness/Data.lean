import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.Transport

/-!
# P08 Stage C, slice S11 — the datum

`Nonlinear.MainData` names about forty-five objects of `CylinderL2 d d` and ties them by four
shapes of naming equation.  This module writes each of them down, as a **finite-mode Gaussian
packet**, built from one base packet by the closure constructors of slices S6 and S11b.  Slice S12
assembles them into a term of `MainData`.

## The base, and why the mode set is what it is

`witBase` carries the symbol `μ ≡ 1` on the mode set `S = {0, ±ℓ₀, ±2ℓ₀}` and `0` off it, so its
velocity profile at every mode of `S` is the plain Gaussian `e^{-τ‖η‖²}` and every point evaluation
the nondegeneracy needs is `exp` of something.  The mode set is **not** minimal on purpose:

* a single mode is annihilated by `Packet.inner_elt`'s orthogonality, because the transport shifts
  modes by the field's mode set `T = {ℓ₀, −ℓ₀}` and `0 ∉ T` is forced (`fieldSymbol_zero`);
* a mode set not closed under negation cannot be `Packet.Real`, and `MainData`'s `hureal` needs
  realness;
* `±2ℓ₀` keeps the transport's image partly inside `S` in **both** directions, which is what keeps
  `𝒱` and `𝒮ᵒᵘᵗ` alive alongside the commutator term.

## The width ladder

Three widths suffice and no induction is needed: `Packet.mulSymbol`, `Packet.dt` and
`Packet.velMul` preserve the width; `Packet.weight` and `Packet.transport` each halve it; and **no
chain of `MainData` applies more than one weight and one transport**.  So every object here is a
packet at `τ`, `τ/2` or `τ/2/2`, and the types line up without any relaxation lemma.

## Regime

Every `d`, every `m`, every real `ε`, `σ`, `lam` and `t`, every `τ > 0`, every `ℓ₀`, on the
parameter range `0 ≤ s < 2` — which is `AnalysisBase`'s Schwartz-membership range for the
Sobolev–Gevrey weight times a Gaussian, and the only restriction in the construction.
-/

open MeasureTheory CylinderFourier FieldTrace
open scoped ComplexConjugate CylinderFourier SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ}

/-! ## The two multiplier symbols, as packet symbols -/

/-- The regularizer symbol `σ_ε(k, η)`, complex-valued: the symbol of `S_ε`. -/
def witSepsSym (ε : ℝ) : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)

@[simp] theorem witSepsSym_apply (ε : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    witSepsSym ε k η = ((sepsSymbol ε k η : ℝ) : ℂ) := rfl

theorem hasTemperateGrowth_witSepsSym (ε : ℝ) (k : Fin d → ℤ) :
    Function.HasTemperateGrowth (witSepsSym ε k) :=
  (hasTemperateGrowth_sepsSymbol_real ε k).ofReal

/-- The regularizer symbol is real and depends on `(k, η)` only through `⟨k, η⟩`, so it is
conjugate-symmetric in the sense `Packet.Real.mulSymbol` needs. -/
theorem witSepsSym_neg (ε : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    witSepsSym ε (-k) η = conj (witSepsSym ε k (-η)) := by
  rw [witSepsSym_apply, witSepsSym_apply, Complex.conj_ofReal, sepsSymbol_def, sepsSymbol_def,
    mixedBracket_neg_left]

/-- The `β`-th `η`-derivative of the regularizer symbol, complex-valued: the symbol of
`T_{∂^β σ_ε}`. -/
def witSepsDerivSym (ε : ℝ) (β : Fin d → ℕ) :
    (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)

theorem hasTemperateGrowth_witSepsDerivSym (ε : ℝ) (β : Fin d → ℕ) (k : Fin d → ℤ) :
    Function.HasTemperateGrowth (witSepsDerivSym ε β k) :=
  hasTemperateGrowth_sepsDerivSymbol ε β k

/-! ## The base packet -/

/-- **The witness's profile mode set** `S = {0, ±ℓ₀, ±2ℓ₀}`.  See the module docstring for the
three separate reasons it is not smaller. -/
def witS (ℓ₀ : Fin d → ℤ) : Finset (Fin d → ℤ) := {0, ℓ₀, -ℓ₀, ℓ₀ + ℓ₀, -(ℓ₀ + ℓ₀)}

theorem zero_mem_witS (ℓ₀ : Fin d → ℤ) : (0 : Fin d → ℤ) ∈ witS ℓ₀ := by
  simp [witS]

theorem self_mem_witS (ℓ₀ : Fin d → ℤ) : ℓ₀ ∈ witS ℓ₀ := by
  simp [witS]

theorem neg_mem_witS_of_mem {ℓ₀ k : Fin d → ℤ} (h : k ∈ witS ℓ₀) : (-k) ∈ witS ℓ₀ := by
  simp only [witS, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with h | h | h | h | h <;> subst h <;> simp

/-- The mode set is closed under negation, which is half of `Packet.Real`. -/
theorem neg_mem_witS (ℓ₀ k : Fin d → ℤ) : (-k) ∈ witS ℓ₀ ↔ k ∈ witS ℓ₀ :=
  ⟨fun h => by simpa using neg_mem_witS_of_mem (ℓ₀ := ℓ₀) h, fun h => neg_mem_witS_of_mem h⟩

/-- The constant symbol `1`, as a Gaussian profile: the base packet's profile on its mode set. -/
def unitProfile (d : ℕ) (τ : ℝ) : GaussProfile d τ where
  mu := fun _ => 1
  hmu := Function.HasTemperateGrowth.const 1

/-- The zero profile, carried by every mode off the mode set. -/
def zeroProfile (d : ℕ) (τ : ℝ) : GaussProfile d τ where
  mu := fun _ => 0
  hmu := Function.HasTemperateGrowth.const 0

/-- **The base packet `f_ε(t)`**: the plain Gaussian `e^{-τ‖η‖²}` on each mode of `S`, and `0`
off it. -/
def witBase (τ : ℝ) (ℓ₀ : Fin d → ℤ) : Packet d τ where
  S := witS ℓ₀
  Φ := fun k => if k ∈ witS ℓ₀ then unitProfile d τ else zeroProfile d τ
  hsupp := fun k hk => by rw [if_neg hk]; rfl

@[simp] theorem witBase_S (τ : ℝ) (ℓ₀ : Fin d → ℤ) : (witBase τ ℓ₀).S = witS ℓ₀ := rfl

@[simp] theorem witBase_Φ (τ : ℝ) (ℓ₀ k : Fin d → ℤ) :
    (witBase τ ℓ₀).Φ k = if k ∈ witS ℓ₀ then unitProfile d τ else zeroProfile d τ := rfl

/-- **The base packet is conjugate-symmetric**, which is what carries `MainData`'s `hureal` all
the way to `B w_γ` through `Packet.Real.mulSymbol`, `Packet.Real.velMul` and
`Packet.Real.weight`. -/
theorem witBase_Real (τ : ℝ) (ℓ₀ : Fin d → ℤ) : (witBase τ ℓ₀).Real := by
  refine ⟨neg_mem_witS ℓ₀, fun k η => ?_⟩
  by_cases hk : k ∈ witS ℓ₀
  · rw [witBase_Φ, witBase_Φ, if_pos hk, if_pos ((neg_mem_witS ℓ₀ k).mpr hk)]
    change (1 : ℂ) = conj (1 : ℂ)
    rw [map_one]
  · rw [witBase_Φ, witBase_Φ, if_neg hk, if_neg (fun h => hk ((neg_mem_witS ℓ₀ k).mp h))]
    change (0 : ℂ) = conj (0 : ℂ)
    rw [map_zero]

/-- **The base packet's coefficient at a mode of `S`**: the plain Gaussian, which is nonzero at
every frequency.  This is the point evaluation every nondegeneracy clause is read through. -/
theorem toSchwartz_witBase {τ : ℝ} (hτ : 0 < τ) (ℓ₀ k : Fin d → ℤ) (hk : k ∈ witS ℓ₀)
    (η : EuclideanSpace ℝ (Fin d)) :
    ((witBase τ ℓ₀).Φ k).toSchwartz hτ η = ((Real.exp (-τ * ‖η‖ ^ 2) : ℝ) : ℂ) := by
  rw [witBase_Φ, if_pos hk, GaussProfile.toSchwartz_apply]
  change (1 : ℂ) * ((Real.exp (-τ * ‖η‖ ^ 2) : ℝ) : ℂ) = _
  rw [one_mul]

theorem toSchwartz_witBase_ne_zero {τ : ℝ} (hτ : 0 < τ) (ℓ₀ k : Fin d → ℤ) (hk : k ∈ witS ℓ₀)
    (η : EuclideanSpace ℝ (Fin d)) : ((witBase τ ℓ₀).Φ k).toSchwartz hτ η ≠ 0 := by
  rw [toSchwartz_witBase hτ ℓ₀ k hk η]
  simp only [ne_eq, Complex.ofReal_eq_zero]
  exact Real.exp_ne_zero _

/-! ## The Fourier potential the datum carries

⚠️ **The witness's potential is `witRho ℓ₀`, not `witW`, and this is a measured correction to the
approved blueprint.**  `thm:P08-main` (`Nonlinear.nonlinear_commutator_estimate`) requires
`‖Ŵ(l)‖ ≤ C_W · |l|^{-(1+γ_W)}` for every `l ≠ 0`, with `C_W` **uniform in `l`**.  The constant
potential `witW ≡ 1` of slice S8 fails that for every `C_W` and every `γ_W ≥ 1`, because the right
side tends to `0` while the left is `1`.  The blueprint's V61 (`exact
nonlinear_commutator_estimate (witnessMainData …) …`) is therefore **unavailable at `Ŵ ≡ 1`**; the
hypothesis was never checked against V45's choice.

The repair costs nothing, because the field only ever sees the *product* `Ŵ·ρ̂` and `ρ̂` is already
the indicator of `{ℓ₀, −ℓ₀}`: taking `Ŵ := ρ̂` leaves `fieldSymbol` unchanged
(`fieldSymbol_witWdecay`, since an indicator is idempotent), hence leaves the field, the drift, the
transport and every slice-S8/S10 statement unchanged, while giving `Ŵ` finite support and so
arbitrarily fast decay. -/
def witWdecay (ℓ₀ : Fin d → ℤ) : (Fin d → ℤ) → ℂ := witRho ℓ₀

/-- The finitely-supported potential generates the **same field** as the constant one, because an
indicator is idempotent and the field only sees the product `Ŵ·ρ̂`. -/
theorem fieldSymbol_witWdecay (ℓ₀ : Fin d → ℤ) :
    fieldSymbol (witWdecay ℓ₀) (witRho ℓ₀) = fieldSymbol (witW (d := d)) (witRho ℓ₀) := by
  funext l
  ext i
  rw [fieldSymbol_apply, fieldSymbol_apply]
  have hidem : witWdecay ℓ₀ l * witRho ℓ₀ l = (1 : ℂ) * witRho ℓ₀ l := by
    change witRho ℓ₀ l * witRho ℓ₀ l = (1 : ℂ) * witRho ℓ₀ l
    by_cases hl : l = ℓ₀ ∨ l = -ℓ₀
    · rw [show witRho ℓ₀ l = (1 : ℂ) from if_pos hl]
    · rw [show witRho ℓ₀ l = (0 : ℂ) from if_neg hl, mul_zero, mul_zero]
  change -Complex.I * ((l i : ℤ) : ℂ) * witWdecay ℓ₀ l * witRho ℓ₀ l
    = -Complex.I * ((l i : ℤ) : ℂ) * witW l * witRho ℓ₀ l
  rw [mul_assoc, mul_assoc, hidem, witW_apply]
  ring

/-- `MainData`'s `hE` at the finitely-supported potential. -/
theorem summable_norm_fieldSymbol_witWdecay (ℓ₀ : Fin d → ℤ) :
    Summable fun l : Fin d → ℤ => ‖fieldSymbol (witWdecay ℓ₀) (witRho ℓ₀) l‖ := by
  rw [fieldSymbol_witWdecay]
  exact summable_norm_fieldSymbol_wit ℓ₀

/-- The potential is real-valued — `MainData`'s `hEfield` forces it, and `MATH-P08-Wreal` names
it. -/
theorem witWdecay_im (ℓ₀ : Fin d → ℤ) (l : Fin d → ℤ) : (witWdecay ℓ₀ l).im = 0 := by
  by_cases hl : l = ℓ₀ ∨ l = -ℓ₀
  · change (witRho ℓ₀ l).im = 0
    rw [show witRho ℓ₀ l = 1 from if_pos hl]
    simp
  · change (witRho ℓ₀ l).im = 0
    rw [show witRho ℓ₀ l = 0 from if_neg hl]
    simp

/-- The potential is even — the second half of `MATH-P08-Wreal`'s requirement. -/
theorem witWdecay_neg (ℓ₀ : Fin d → ℤ) (l : Fin d → ℤ) :
    witWdecay ℓ₀ (-l) = witWdecay ℓ₀ l := by
  have h := witRho_neg ℓ₀ l
  have hre : conj (witRho ℓ₀ l) = witRho ℓ₀ l := by
    by_cases hl : l = ℓ₀ ∨ l = -ℓ₀
    · rw [show witRho ℓ₀ l = 1 from if_pos hl, map_one]
    · rw [show witRho ℓ₀ l = 0 from if_neg hl, map_zero]
  change witRho ℓ₀ (-l) = witRho ℓ₀ l
  rw [h, hre]

/-- The potential's decay hypothesis, at any `C_W` large enough for the single mode `ℓ₀`.  It is
**satisfiable**: `ℓ₀` is fixed and `C_W` is free, so `C_W := latticeNorm ℓ₀ ^ (1 + γ_W)` works. -/
theorem norm_witWdecay_le (ℓ₀ : Fin d → ℤ) (C_W γW : ℝ) (hC_W : 0 < C_W)
    (hbd : 1 ≤ C_W * latticeNorm ℓ₀ ^ (-(1 + γW))) (l : Fin d → ℤ) (_hl : l ≠ 0) :
    ‖witWdecay ℓ₀ l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)) := by
  by_cases hmem : l = ℓ₀ ∨ l = -ℓ₀
  · have hnorm : latticeNorm l = latticeNorm ℓ₀ := by
      rcases hmem with h | h
      · rw [h]
      · rw [h, latticeNorm, latticeNorm, latticeToEuclidean_neg, norm_neg]
    have h1 : ‖witWdecay ℓ₀ l‖ = 1 := by
      change ‖witRho ℓ₀ l‖ = 1
      rw [show witRho ℓ₀ l = 1 from if_pos hmem, norm_one]
    rw [h1, hnorm]
    exact hbd
  · have h0 : ‖witWdecay ℓ₀ l‖ = 0 := by
      change ‖witRho ℓ₀ l‖ = 0
      rw [show witRho ℓ₀ l = 0 from if_neg hmem, norm_zero]
    rw [h0]
    have hpos : (0 : ℝ) ≤ latticeNorm l ^ (-(1 + γW)) := by
      refine Real.rpow_nonneg ?_ _
      exact norm_nonneg _
    positivity

/-! ## The datum's objects

Each is one application of a closure constructor to an earlier one.  The comment on each names the
`MainData` field it inhabits. -/

/-- `g = S_ε f_ε(t)`. -/
def witG (τ ε : ℝ) (ℓ₀ : Fin d → ℤ) : Packet d τ :=
  (witBase τ ℓ₀).mulSymbol (witSepsSym ε) (hasTemperateGrowth_witSepsSym ε)

/-- `L g`, the transport image of the regularized profile. -/
def witLg {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) (ℓ₀ : Fin d → ℤ) : Packet d (τ / 2) :=
  (witG τ ε ℓ₀).transport hτ t ℓ₀

/-- `S_ε L g`. -/
def witSepsLg {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) (ℓ₀ : Fin d → ℤ) : Packet d (τ / 2) :=
  (witLg hτ ε t ℓ₀).mulSymbol (witSepsSym ε) (hasTemperateGrowth_witSepsSym ε)

/-- `u_γ = v^γ f_ε(t)`. -/
def witUu (τ : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d τ :=
  (witBase τ ℓ₀).velMul γ

/-- `B u_γ`. -/
def witBuu {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (σ lam : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2) :=
  (witUu τ ℓ₀ γ).weight hτ (σ + 1) lam s hs0 hs2

/-- `S_ε u_γ`. -/
def witSepsu (τ ε : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d τ :=
  (witUu τ ℓ₀ γ).mulSymbol (witSepsSym ε) (hasTemperateGrowth_witSepsSym ε)

/-- `B S_ε u_γ`. -/
def witBSepsu {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2) :=
  (witSepsu τ ε ℓ₀ γ).weight hτ (σ + 1) lam s hs0 hs2

/-- `w_γ = v^γ g`. -/
def witWw (τ ε : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d τ :=
  (witG τ ε ℓ₀).velMul γ

/-- `B w_γ` — the object `𝒯_γ` pairs against. -/
def witBW {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2) :=
  (witWw τ ε ℓ₀ γ).weight hτ (σ + 1) lam s hs0 hs2

/-- `L w_γ`. -/
def witLw {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    Packet d (τ / 2) :=
  (witWw τ ε ℓ₀ γ).transport hτ t ℓ₀

/-- `B L w_γ`, the first half of the commutator. -/
def witBLw {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2 / 2) :=
  (witLw hτ ε t ℓ₀ γ).weight (half_pos hτ) (σ + 1) lam s hs0 hs2

/-- The forward normalization `(2π)^{d/2}` of `eq:P08-topgone`, as a complex scalar. -/
def descendScalarC (d : ℕ) : ℂ := ((descendScalar d : ℝ) : ℂ)

/-- Its inverse `(2π)^{-d/2}`, the scalar the lift carries.  Both are **forced**, not chosen:
`hBw` forces their product to be `1` and `LiftL2Transport` forces the square of the second times
`(2π)^d` to be `1`. -/
def upliftScalarC (d : ℕ) : ℂ := ((descendScalar d : ℝ) : ℂ)⁻¹

theorem descendScalarC_def (d : ℕ) : descendScalarC d = ((descendScalar d : ℝ) : ℂ) := rfl

theorem descendScalarC_ne_zero (d : ℕ) : descendScalarC d ≠ 0 := by
  rw [descendScalarC]
  simp only [ne_eq, Complex.ofReal_eq_zero]
  exact (descendScalar_pos d).ne'

theorem descendScalarC_mul_upliftScalarC (d : ℕ) :
    descendScalarC d * upliftScalarC d = 1 :=
  mul_inv_cancel₀ (descendScalarC_ne_zero d)

theorem conj_upliftScalarC (d : ℕ) : conj (upliftScalarC d) = upliftScalarC d := by
  rw [upliftScalarC, map_inv₀, Complex.conj_ofReal]

/-- The packet whose lift is `MainData`'s `ulift γ`: `B w_γ` rescaled by the forced
`(2π)^{-d/2}`. -/
def witUliftPacket {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2) :=
  (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).constMul (upliftScalarC d)

/-- `L B w_γ`, the second half of the commutator.  It is built from the **rescaled** packet and
rescaled back, because `MainData`'s `hLBw` reads it through the descent of the skew integrand at
`ulift γ`, and the two scalars cancel. -/
def witLBW {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2 / 2) :=
  ((witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).transport (half_pos hτ) t ℓ₀).constMul
    (descendScalarC d)

/-- `𝒟ₜ g`. -/
def witDtg (τ ε t : ℝ) (ℓ₀ : Fin d → ℤ) (j : Fin d) : Packet d τ :=
  (witG τ ε ℓ₀).dt t j

/-- `𝒟ₜ w_γ`. -/
def witDtwEl (τ ε t : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) (j : Fin d) : Packet d τ :=
  (witWw τ ε ℓ₀ γ).dt t j

/-- `𝒟ₜ B w_γ`. -/
def witDtBW {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) (j : Fin d) : Packet d (τ / 2) :=
  (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).dt t j

/-- `𝓕_{ε,j} w_{γ−e_j}`. -/
def witFw {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) (j : Fin d) :
    Packet d (τ / 2) :=
  (witWw τ ε ℓ₀ (γ - Pi.single j 1)).fieldMul hτ t ℓ₀ j

/-- `B(𝓕_{ε,j} w_{γ−e_j})` — the object `𝒱` is built from. -/
def witBFw {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) (j : Fin d) : Packet d (τ / 2 / 2) :=
  (witFw hτ ε t ℓ₀ γ j).weight (half_pos hτ) (σ + 1) lam s hs0 hs2

/-- `v^γ L g`. -/
def witVaLg {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    Packet d (τ / 2) :=
  (witLg hτ ε t ℓ₀).velMul γ

/-- `B(v^γ L g)`. -/
def witBvaLg {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2 / 2) :=
  (witVaLg hτ ε t ℓ₀ γ).weight (half_pos hτ) (σ + 1) lam s hs0 hs2

/-- `S_ε B(v^γ L g)`. -/
def witSepsBvaLg {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2 / 2) :=
  (witBvaLg hτ hs0 hs2 ε σ lam t ℓ₀ γ).mulSymbol (witSepsSym ε)
    (hasTemperateGrowth_witSepsSym ε)

/-- `v^γ S_ε L g`. -/
def witVaSepsLg {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    Packet d (τ / 2) :=
  (witSepsLg hτ ε t ℓ₀).velMul γ

/-- `B(v^γ S_ε L g)` — the second slot of `𝒯_γ`. -/
def witBvaSepsLg {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : Packet d (τ / 2 / 2) :=
  (witVaSepsLg hτ ε t ℓ₀ γ).weight (half_pos hτ) (σ + 1) lam s hs0 hs2

/-- `T_{∂^β σ_ε}(v^γ L g)`, the `𝒮ᵒᵘᵗ` symbol image. -/
def witTout {τ : ℝ} (hτ : 0 < τ) (ε t : ℝ) (ℓ₀ : Fin d → ℤ) (β γ : Fin d → ℕ) :
    Packet d (τ / 2) :=
  (witVaLg hτ ε t ℓ₀ γ).mulSymbol (witSepsDerivSym ε β) (hasTemperateGrowth_witSepsDerivSym ε β)

/-- `B T_{∂^β σ_ε}(v^γ L g)`. -/
def witToutB {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (β γ : Fin d → ℕ) : Packet d (τ / 2 / 2) :=
  (witTout hτ ε t ℓ₀ β γ).weight (half_pos hτ) (σ + 1) lam s hs0 hs2

/-- `T_{∂^β σ_ε} u_γ`, the `𝒮ⁱⁿ` symbol image. -/
def witTin (τ ε : ℝ) (ℓ₀ : Fin d → ℤ) (β γ : Fin d → ℕ) : Packet d τ :=
  (witUu τ ℓ₀ γ).mulSymbol (witSepsDerivSym ε β) (hasTemperateGrowth_witSepsDerivSym ε β)

/-- `B T_{∂^β σ_ε} u_γ` — the object `𝒮ⁱⁿ` is built from. -/
def witTinB {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam : ℝ)
    (ℓ₀ : Fin d → ℤ) (β γ : Fin d → ℕ) : Packet d (τ / 2) :=
  (witTin τ ε ℓ₀ β γ).weight hτ (σ + 1) lam s hs0 hs2

/-- `T_{∂^β σ_ε}(B L w_γ)`. -/
def witTBLw {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (β γ : Fin d → ℕ) : Packet d (τ / 2 / 2) :=
  (witBLw hτ hs0 hs2 ε σ lam t ℓ₀ γ).mulSymbol (witSepsDerivSym ε β)
    (hasTemperateGrowth_witSepsDerivSym ε β)

/-- `T_{∂^β σ_ε}(B 𝓕_{ε,j} w_{γ−e_j})`. -/
def witTBFw {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam t : ℝ)
    (ℓ₀ : Fin d → ℤ) (β γ : Fin d → ℕ) (j : Fin d) : Packet d (τ / 2 / 2) :=
  (witBFw hτ hs0 hs2 ε σ lam t ℓ₀ γ j).mulSymbol (witSepsDerivSym ε β)
    (hasTemperateGrowth_witSepsDerivSym ε β)

/-! ## Realness along the chain to `B w_γ`

`MainData`'s `hureal` is stated at `ulift γ`, so the conjugate symmetry of the base has to survive
three constructors.  Each step is one closure lemma of `Witness/PacketAlgebra.lean`. -/

theorem witG_Real (τ ε : ℝ) (ℓ₀ : Fin d → ℤ) : (witG τ ε ℓ₀).Real :=
  (witBase_Real τ ℓ₀).mulSymbol _ (witSepsSym_neg ε)

theorem witWw_Real {τ : ℝ} (hτ : 0 < τ) (ε : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    (witWw τ ε ℓ₀ γ).Real :=
  Packet.Real.velMul hτ (witG_Real τ ε ℓ₀) γ

theorem witBW_Real {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) (ε σ lam : ℝ)
    (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) : (witBW hτ hs0 hs2 ε σ lam ℓ₀ γ).Real :=
  Packet.Real.weight hτ (witWw_Real hτ ε ℓ₀ γ) (σ + 1) lam s hs0 hs2

theorem witUliftPacket_Real {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    (ε σ lam : ℝ) (ℓ₀ : Fin d → ℤ) (γ : Fin d → ℕ) :
    (witUliftPacket hτ hs0 hs2 ε σ lam ℓ₀ γ).Real :=
  Packet.Real.constMul (witBW_Real hτ hs0 hs2 ε σ lam ℓ₀ γ) (conj_upliftScalarC d)

end

end LandauDamping.Nonlinear.Witness
