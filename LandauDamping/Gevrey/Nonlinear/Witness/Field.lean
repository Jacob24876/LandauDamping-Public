import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.Lift
import LandauDamping.Gevrey.Background.Identity

/-!
# P08 Stage C, slice S8 — the witness's field

`Nonlinear.MainData` does not let the drift field be chosen freely. `hEfield` pins it to
`fieldOfCoeff (fieldSymbol W ρ) ∘ boxToTorus` and `hFpull` pins the drift to the free-transport
pullback of that, so the field is determined by the two mode families `W` and `ρ`. This module
picks them, computes the field in closed form, and discharges every `MainData` field that mentions
either.

⚠️ **The datum does not carry this module's `witW`.**  See "The field in closed form" below: slice
S11 replaced the potential by `Witness.witWdecay = witRho`, so at `witnessMainData` the `hE` row of
the table is `summable_norm_fieldSymbol_witWdecay` (`Witness/Data.lean`), not
`summable_norm_fieldSymbol_wit`.  Every other row is the datum's, unchanged — the two potentials
generate the **same field** (`fieldSymbol_witWdecay`), which is why nothing else here moved.

| `MainData` field | discharged by |
|---|---|
| `hE` | `summable_norm_fieldSymbol_wit` (**at the datum: `summable_norm_fieldSymbol_witWdecay`**) |
| `hrho` | `summable_rho_wit` |
| `hEfield` | `ofReal_witEfield` |
| `hEdiff` | `differentiable_witEfield` |
| `hFpull` | `witFdrift_apply` (`rfl`) |
| `hFsmooth` | `contDiff_witFdrift` |

## `0` is not an available field mode, and a constant field is therefore unavailable

`fieldSymbol W ρ ℓ = -i·ℓ·Ŵ(ℓ)·ρ̂(ℓ)` carries the factor `ℓ_j`, so **`fieldSymbol W ρ 0 = 0` for
every `W` and every `ρ`** (`fieldSymbol_zero`). The zero mode of the field vanishes identically;
`hEfield` therefore forces `E` to have zero mean, and a nonzero *constant* field — which an earlier
design for this witness wanted, because it decouples `E` from the profile — **does not exist**.
The drift field is genuinely `z`-dependent, and through `hFpull` genuinely `v`-dependent whenever
`t ≠ 0`. Do not retry that design.

Consequently the field's mode set is `T = {ℓ₀, -ℓ₀}` with `0 ∉ T` — gate **G-S(a)** — and the
profile mode set must be closed enough to absorb a shift by `±ℓ₀`, which is the measured reason
`Packet.inner_elt`'s single-mode trap forces `{0, ±ℓ₀, ±2ℓ₀}` rather than one mode.

## The field in closed form, and its sign

`W := 1` (real and even, as `MATH-P08-Wreal` requires of a `W` that meets `hEfield`) and
`ρ := 1` on `{ℓ₀, -ℓ₀}`, `0` elsewhere (conjugate-symmetric, so the field is real).

⚠️ **`witW` is not the witness's potential, and this paragraph called it one until 2026-08-09.**
`thm:P08-main` additionally requires `‖Ŵ(l)‖ ≤ C_W·|l|^{-(1+γ_W)}` with `C_W` uniform in `l`, and
`witW ≡ 1` satisfies that for **no** constant — the right side tends to `0` while the left is `1`.
`Nonlinear.Witness.witnessMainData` therefore carries `Witness.witWdecay ℓ₀ = witRho ℓ₀`
(`Witness/Data.lean`), which has finite support and hence arbitrarily fast decay. **Nothing in
this module changes**, because the field only ever sees the product `Ŵ·ρ̂` and an indicator is
idempotent: `fieldSymbol_witWdecay` says the two potentials generate the same field, so `witEfield`,
`witFdrift` and every statement below are the datum's verbatim. `witW` is kept as the module's own
minimal choice and as the object `fieldSymbol_witWdecay` compares against.

The two conjugate modes combine to

`E(x)_j = 2 ℓ₀_j sin(⟪ℓ₀, x⟫)`.

⚠️ **The sign is `+2`, and the approved blueprint's V45 says `2·(−ℓ₀_j)`.** Measured, not guessed:
`fieldSymbol`'s own `−i` and the `−i` from the `−ℓ₀` mode combine as
`i ℓ₀_j (e^{−iθ} − e^{iθ}) = i ℓ₀_j (−2i sin θ) = +2 ℓ₀_j sin θ`, and `ofReal_witEfield` is the
proof. The blueprint flagged exactly this as the item's risk ("a sign error here silently makes
`hEfield` unprovable"); the flag was right and the sign it recorded was not.

## Regime

Every `d`, every mode `ℓ₀` (**including `ℓ₀ = 0`**, where both sides degenerate to `0` and the
statements stay true), every `t`, every `σ`, `lam`, `s`. No positivity, no size and no
nonvanishing hypothesis appears in this module; `ℓ₀ ≠ 0` is needed only downstream, where the
field must actually move a mode.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ}

/-! ## V43 — the zero mode of the field vanishes, for every `W` and every `ρ` -/

/-- **V43.** The field symbol's zero mode is `0`, whatever the potential and the density are.

`fieldSymbol W ρ ℓ = -i·ℓ·Ŵ(ℓ)·ρ̂(ℓ)` carries the factor `(ℓ_j : ℂ)`, which is `0` at `ℓ = 0` in
every component.

⚠️ **This is the recorded reason a constant nonzero drift field is unavailable to this witness.**
`MainData.hEfield` pins `Efield` to `fieldOfCoeff (fieldSymbol W rho) ∘ boxToTorus`, so `Efield`
has zero mean and a constant `Efield` is necessarily `0` — which would make the transport `L`, and
with it the whole commutator, identically zero. A later reader who "simplifies" the witness by
taking a constant field is undoing the design, not improving it. -/
theorem fieldSymbol_zero (W ρ : (Fin d → ℤ) → ℂ) : fieldSymbol W ρ 0 = 0 := by
  ext j
  rw [fieldSymbol_apply]
  change -Complex.I * ((0 : ℤ) : ℂ) * W 0 * ρ 0 = 0
  simp

/-! ## V42 — the witness's potential and density -/

/-- **V42.** The witness's Fourier potential: `Ŵ ≡ 1`.

Real and even in the mode, which is what `MATH-P08-Wreal` asks of a `W` compatible with
`MainData.hEfield`'s realness. -/
def witW : (Fin d → ℤ) → ℂ := fun _ => 1

@[simp] theorem witW_apply (k : Fin d → ℤ) : (witW k : ℂ) = 1 := rfl

/-- **V42.** The witness's Fourier density: the indicator of the conjugate pair `{ℓ₀, -ℓ₀}`.

Finitely supported, so every summability hypothesis of `MainData` is a finite sum; and
conjugate-symmetric (`witRho_neg`), so the field it generates is real. -/
def witRho (ℓ₀ : Fin d → ℤ) : (Fin d → ℤ) → ℂ :=
  fun k => if k = ℓ₀ ∨ k = -ℓ₀ then 1 else 0

/-- The witness's density is conjugate-symmetric — the clause that makes `witEfield` real. -/
theorem witRho_neg (ℓ₀ k : Fin d → ℤ) : witRho ℓ₀ (-k) = conj (witRho ℓ₀ k) := by
  have hiff : ((-k) = ℓ₀ ∨ (-k) = -ℓ₀) ↔ (k = ℓ₀ ∨ k = -ℓ₀) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (by rw [← h, neg_neg])
      · exact Or.inl (neg_injective h)
    · rintro (h | h)
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, neg_neg])
  by_cases hk : k = ℓ₀ ∨ k = -ℓ₀
  · simp only [witRho, if_pos (hiff.mpr hk), if_pos hk, map_one]
  · simp only [witRho, if_neg (fun h => hk (hiff.mp h)), if_neg hk, map_zero]

/-- The witness's density vanishes off the conjugate pair. -/
theorem witRho_eq_zero (ℓ₀ k : Fin d → ℤ) (hk : k ≠ ℓ₀) (hk' : k ≠ -ℓ₀) :
    witRho ℓ₀ k = 0 := by
  simp only [witRho, if_neg (show ¬(k = ℓ₀ ∨ k = -ℓ₀) from fun h => h.elim hk hk')]

/-- The witness's field symbol vanishes off the conjugate pair `T = {ℓ₀, -ℓ₀}` — the mode set of
the drift field, from which `0` is excluded by `fieldSymbol_zero`. -/
theorem fieldSymbol_wit_eq_zero (ℓ₀ k : Fin d → ℤ) (hk : k ≠ ℓ₀) (hk' : k ≠ -ℓ₀) :
    fieldSymbol (witW (d := d)) (witRho ℓ₀) k = 0 := by
  ext i
  rw [fieldSymbol_apply, witRho_eq_zero ℓ₀ k hk hk', mul_zero]
  rfl

/-! ## V44 — the two summability hypotheses, by finite support -/

/-- **V44.** `MainData`'s `hE`: the witness's field modes are absolutely summable.

A finite sum, not a decay estimate: the symbol vanishes off `{ℓ₀, -ℓ₀}`. -/
theorem summable_norm_fieldSymbol_wit (ℓ₀ : Fin d → ℤ) :
    Summable fun l : Fin d → ℤ => ‖fieldSymbol (witW (d := d)) (witRho ℓ₀) l‖ := by
  classical
  refine summable_of_ne_finset_zero (s := ({ℓ₀, -ℓ₀} : Finset (Fin d → ℤ))) fun l hl => ?_
  rw [fieldSymbol_wit_eq_zero ℓ₀ l (fun h => hl (by simp [h]))
    (fun h => hl (by simp [h])), norm_zero]

/-- **V44.** `MainData`'s `hrho`: `‖Aρ_ε(t)‖ < ∞`, in the form `streamNormA` is built from.

Again a finite sum. **Every parameter is free** — `σ`, `lam`, `s` and `t` are arbitrary and of
either sign — because the weight is only ever evaluated at the two modes of the support. -/
theorem summable_rho_wit (ℓ₀ : Fin d → ℤ) (σ lam s t : ℝ) :
    Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖witRho ℓ₀ k‖) ^ 2 := by
  classical
  refine summable_of_ne_finset_zero (s := ({ℓ₀, -ℓ₀} : Finset (Fin d → ℤ))) fun l hl => ?_
  rw [witRho_eq_zero ℓ₀ l (fun h => hl (by simp [h])) (fun h => hl (by simp [h])), norm_zero,
    mul_zero, zero_pow (two_ne_zero)]

/-! ## V45 — the field in closed form -/

/-- The lattice phase `x ↦ ⟪ℓ₀, x⟫` on the `2π`-box, as a continuous linear functional. It is its
own derivative, which is what makes `witEfield` smooth with no computation. The complexification
is `Nonlinear.modeCLM`. -/
def witPhaseCLM (ℓ₀ : Fin d → ℤ) : Geometry.X d →L[ℝ] ℝ :=
  ∑ i : Fin d, (ℓ₀ i : ℝ) • (ContinuousLinearMap.proj i : Geometry.X d →L[ℝ] ℝ)

theorem witPhaseCLM_apply (ℓ₀ : Fin d → ℤ) (x : Geometry.X d) :
    witPhaseCLM ℓ₀ x = ∑ i : Fin d, (ℓ₀ i : ℝ) * x i := by
  simp [witPhaseCLM]

/-- **V45.** The witness's electric field on the `2π`-box: `E(x)_j = 2 ℓ₀_j sin(⟪ℓ₀, x⟫)`.

A finite trigonometric polynomial, hence real, smooth and `2π`-periodic. See the module docstring
for the sign, which is **not** the one the approved blueprint recorded. -/
def witEfield (ℓ₀ : Fin d → ℤ) : Geometry.X d → (Fin d → ℝ) :=
  fun x j => 2 * (ℓ₀ j : ℝ) * Real.sin (witPhaseCLM ℓ₀ x)

theorem witEfield_apply (ℓ₀ : Fin d → ℤ) (x : Geometry.X d) (j : Fin d) :
    witEfield ℓ₀ x j = 2 * (ℓ₀ j : ℝ) * Real.sin (∑ i : Fin d, (ℓ₀ i : ℝ) * x i) := by
  rw [show witEfield ℓ₀ x j = 2 * (ℓ₀ j : ℝ) * Real.sin (witPhaseCLM ℓ₀ x) from rfl,
    witPhaseCLM_apply]

/-- **V45 — the identification `MainData.hEfield` demands.** The closed-form field *is* the
synthesis of the witness's field symbol, read through the `2π`-cover.

This is where the sign is pinned: `fieldSymbol`'s `-i` at the mode `ℓ₀` and at the mode `-ℓ₀`
combine to `i ℓ₀_j (e^{-iθ} - e^{iθ}) = 2 ℓ₀_j sin θ`.

Regime: every `ℓ₀`, including `ℓ₀ = 0`, where both sides are `0`. -/
theorem ofReal_witEfield (ℓ₀ : Fin d → ℤ) (x : Geometry.X d) (j : Fin d) :
    ((witEfield ℓ₀ x j : ℝ) : ℂ)
      = Background.fieldOfCoeff (fieldSymbol (witW (d := d)) (witRho ℓ₀))
          (Internal.TorusBox.boxToTorus x) j := by
  classical
  rw [Background.fieldOfCoeff_apply_eq_torusSynthesis (summable_norm_fieldSymbol_wit ℓ₀) _ j,
    Background.torusSynthesis,
    tsum_eq_sum (s := ({ℓ₀, -ℓ₀} : Finset (Fin d → ℤ))) fun l hl => by
      rw [fieldSymbol_wit_eq_zero ℓ₀ l (fun h => hl (by simp [h])) (fun h => hl (by simp [h]))]
      change UnitAddTorus.mFourier l (Internal.TorusBox.boxToTorus x) * (0 : ℂ) = 0
      rw [mul_zero]]
  by_cases hℓ : ℓ₀ = 0
  · subst hℓ
    have hzero : ∀ l : Fin d → ℤ,
        fieldSymbol (witW (d := d)) (witRho (0 : Fin d → ℤ)) l = 0 := by
      intro l
      by_cases hl : l = 0
      · subst hl; exact fieldSymbol_zero _ _
      · exact fieldSymbol_wit_eq_zero 0 l hl (by rwa [neg_zero])
    rw [witEfield_apply]
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, hzero]
    change (0 : ℂ) = ∑ _l ∈ ({(0 : Fin d → ℤ), -(0 : Fin d → ℤ)} : Finset (Fin d → ℤ)),
      UnitAddTorus.mFourier _ (Internal.TorusBox.boxToTorus x) * (0 : ℂ)
    simp
  -- `ℓ₀ ≠ 0`, so the conjugate pair really has two elements
  have hne : ℓ₀ ≠ -ℓ₀ := by
    intro h
    refine hℓ (funext fun i => ?_)
    have hi : ℓ₀ i = -(ℓ₀ i) := congrFun h i
    change ℓ₀ i = (0 : Fin d → ℤ) i
    simp only [Pi.zero_apply]
    omega
  set θ : ℝ := ∑ i : Fin d, (ℓ₀ i : ℝ) * x i with hθ
  have hmode : UnitAddTorus.mFourier ℓ₀ (Internal.TorusBox.boxToTorus x)
      = Complex.exp (Complex.I * (θ : ℂ)) := Internal.TorusBox.mFourier_boxToTorus ℓ₀ x
  have hphase : (∑ i : Fin d, (((-ℓ₀) i : ℤ) : ℝ) * x i) = -θ := by
    simp only [hθ, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  have hmode' : UnitAddTorus.mFourier (-ℓ₀) (Internal.TorusBox.boxToTorus x)
      = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
    rw [Internal.TorusBox.mFourier_boxToTorus (-ℓ₀) x, hphase]
  have hsym : fieldSymbol (witW (d := d)) (witRho ℓ₀) ℓ₀ j
      = -Complex.I * ((ℓ₀ j : ℝ) : ℂ) := by
    rw [fieldSymbol_apply]
    change -Complex.I * ((ℓ₀ j : ℤ) : ℂ) * (1 : ℂ) * witRho ℓ₀ ℓ₀ = _
    rw [show witRho ℓ₀ ℓ₀ = 1 from if_pos (Or.inl rfl)]
    push_cast
    ring
  have hsym' : fieldSymbol (witW (d := d)) (witRho ℓ₀) (-ℓ₀) j
      = Complex.I * ((ℓ₀ j : ℝ) : ℂ) := by
    rw [fieldSymbol_apply]
    change -Complex.I * (((-ℓ₀) j : ℤ) : ℂ) * (1 : ℂ) * witRho ℓ₀ (-ℓ₀) = _
    rw [show witRho ℓ₀ (-ℓ₀) = 1 from if_pos (Or.inr rfl)]
    simp only [Pi.neg_apply, Int.cast_neg]
    push_cast
    ring
  have heuler : Complex.exp (Complex.I * (θ : ℂ))
      = Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
    rw [mul_comm]
    exact Complex.exp_mul_I (θ : ℂ)
  have heuler' : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))
      = Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [Finset.sum_pair hne, hmode, hmode', hsym, hsym', heuler, heuler', witEfield_apply, ← hθ]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sin]
  push_cast
  linear_combination (2 * ((ℓ₀ j : ℝ) : ℂ) * Complex.sin (θ : ℂ)) * Complex.I_mul_I

/-- **V45.** `MainData`'s `hEdiff`: the field is componentwise differentiable. -/
theorem differentiable_witEfield (ℓ₀ : Fin d → ℤ) (j : Fin d) :
    Differentiable ℝ (fun x : Geometry.X d => witEfield ℓ₀ x j) :=
  (Real.differentiable_sin.comp (witPhaseCLM ℓ₀).differentiable).const_mul _

/-- **V45.** The field is `C^∞`, which is what the drift's smoothness is inherited from. -/
theorem contDiff_witEfield (ℓ₀ : Fin d → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (witEfield ℓ₀ : Geometry.X d → (Fin d → ℝ)) := by
  refine contDiff_pi.mpr fun j => ?_
  exact contDiff_const.mul (Real.contDiff_sin.comp (witPhaseCLM ℓ₀).contDiff)

/-! ## V46 — the drift field -/

/-- **V46.** The witness's drift field: the free-transport pullback `F(z,v) = E(z + t v)` of the
electric field. This is `MainData`'s `Fdrift`, and `hFpull` holds by `rfl`.

**Genuinely `v`-dependent whenever `t ≠ 0` and `ℓ₀ ≠ 0`** — see the module docstring on why a
`v`-independent drift is not available here. -/
def witFdrift (t : ℝ) (ℓ₀ : Fin d → ℤ) : Geometry.X d → Geometry.X d → (Fin d → ℝ) :=
  fun z v j => witEfield ℓ₀ (z + t • v) j

/-- **V46.** `MainData`'s `hFpull`, verbatim and by `rfl`. -/
theorem witFdrift_apply (t : ℝ) (ℓ₀ : Fin d → ℤ) (z v : Geometry.X d) (j : Fin d) :
    witFdrift t ℓ₀ z v j = witEfield ℓ₀ (z + t • v) j := rfl

/-- **V46.** `MainData`'s `hFsmooth`: the drift field is `C^∞` on the product. -/
theorem contDiff_witFdrift (t : ℝ) (ℓ₀ : Fin d → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Geometry.X d × Geometry.X d => witFdrift t ℓ₀ p.1 p.2) :=
  (contDiff_witEfield ℓ₀).comp (contDiff_fst.add (contDiff_snd.const_smul t))

end

end LandauDamping.Nonlinear.Witness
