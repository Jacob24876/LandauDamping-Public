import Mathlib
import AnalysisBase.HarmonicAnalysis.GaussProfileNonvanishing
import LandauDamping.Gevrey.Nonlinear.Witness.Transport

/-!
# P08 Stage C, slice S13a — the nonvanishing calculus of a finite-mode Gaussian packet

Inhabiting `Nonlinear.MainData` closes nothing on its own: **the all-zero datum inhabits it too**
(measured, and recorded in `MATH-P08-decomp-nonvacuity`'s own amendment).  What turns the
inhabitation of `Witness/Assemble.lean` into a result is a nondegeneracy conclusion about the
datum's *named* objects, and this module is the packet-level half of the calculus that conclusion
is written in.

## The two sides, and which one each obstacle lives on

A packet's profile `Φ_k` is carried on the **Fourier side** as a symbol `mu` times a Gaussian, and
`Packet.srcCoeffIntegral_elt` reads it there pointwise.  Four of the five closure constructors are
plain multiplications there — `mulSymbol` by `σ_ε`, `weight` by `W_{σ,λ,s}`, `constMul`, and the
field/transport chirp — so their nonvanishing is a pointwise product of explicit factors.

`Packet.velMul γ` is the exception: on the Fourier side it is `∂^γ_η`, which **annihilates the
value at the origin** for `γ ≠ 0`, so the point evaluation at `η = 0` that a naive reading of the
blueprint's V62 sketch performs is simply false there.  Measured, and it is the reason this module
exists.  On the **velocity side** the same constructor is multiplication by the real monomial
`v^γ`, which is nonzero off the coordinate hyperplanes; `GaussProfile.toVel_monomialMul` is the
bridge, and `srcFtCLE` lets a nonvanishing statement be carried across in either direction
(`GaussProfile.toVel_ne_zero_of_toSchwartz_apply`, `GaussProfile.exists_toSchwartz_ne_zero`).

## The one tool that does all the work

`CylinderFourier.exists_ne_zero_of_perturb`: if `u` is continuous and nonzero at `v₀`, and `q` is
nonzero along a punctured line through `v₀`, then `q·u` is nonzero *somewhere*.  Every obstacle
above is an instance: `q` is a velocity monomial (perturb by the indicator of the vanishing
coordinates), an affine function of the frequency (perturb along its gradient), or a difference of
Sobolev–Gevrey weights (perturb along the field mode).  Nothing here needs a Hermite polynomial, a
zero-set estimate, or the phrase "not identically zero".

## Promotion record

**The general-purpose half of this module has been promoted and is no longer here.**  It landed in
`AnalysisBase` on 2026-08-09, unchanged, in the same round trip that deleted it from this
repository (register: `PROM-P08-base`, now delivered):

* `AnalysisBase/HarmonicAnalysis/GaussProfileNonvanishing.lean` — the perturbation tool
  (`eventually_ne_nhdsNE`, `eventually_affine_ne_zero`, `exists_ne_zero_of_perturb`) and the four
  `GaussProfile` lemmas that cross the source transform, including
  `GaussProfile.toVel_monomialMul_ne_zero`.  Imported above.
* `AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/Weight.lean` — `rpow_mul_exp_strictMono`,
  `sobolevGevreyWeight_ne_of_mixedBracket_ne` and `mixedBracket_ne_of_sq_ne`, the statements that
  make the Sobolev–Gevrey weight separate distinct mixed brackets.  They reach this file
  transitively.

Every name is unchanged, so downstream call sites in `Witness/Nondegeneracy.lean` and
`Witness/HermiteNonvanishing.lean` read exactly as they did.

**`real_inner_euclidean` is gone, and it was not promoted.**  Until 2026-08-10 this file also
declared `CylinderFourier.real_inner_euclidean (a b) : (inner ℝ a b : ℝ) = ∑ i, a i * b i` on
`EuclideanSpace ℝ (Fin n)`, closed by
`simp [PiLp.inner_apply, real_inner_eq_re_inner, RCLike.inner_apply, mul_comm]`, together with the
note that it stayed here deliberately because the promotion round trip was not permitted to make a
proof edit.  `AnalysisBase` proves that statement character for character as
`CylinderFourier.real_inner_euclidean_eq_sum` (`Cylinder/SourceNormalized/Words.lean`, by
polarization from `norm_sq_eq_sum_sq`), so promoting it would have added a second name for one
lemma.  The declaration is now **deleted** and its one call site,
`sum_fieldSymbol_mul_dtSymbol`'s final `rw`, points at the base library's lemma instead; the two
proofs really are different arguments — the base library's docstring records that the
`RCLike.inner_apply` route the deleted copy used does not fire on its route — so the call site was
re-checked against the base lemma rather than assumed interchangeable.  Register:
`HYG-P08-inner-euclidean-dup`, closed.

## Regime

Every `d`, every `τ > 0`, every packet, every mode, arbitrary `t` of either sign.  Nothing in this
file constrains a parameter; the weight comparison that does (`0 < σ`, `0 ≤ lam`, `0 ≤ s`) is now
`AnalysisBase`'s `sobolevGevreyWeight_ne_of_mixedBracket_ne`, and those are hypotheses the
blueprint's V62 carries and `witnessMainData` does **not**.
-/

open MeasureTheory CylinderFourier FieldTrace
open scoped ComplexConjugate CylinderFourier SchwartzMap

noncomputable section

namespace LandauDamping.Nonlinear.Witness

namespace Packet

variable {d : ℕ} {τ τ' : ℝ}

/-! ## Reading nonvanishing off a single profile value -/

/-- **A packet whose profile is nonzero at one frequency has a nonzero element.**

No mode-set side condition: a mode outside `S` carries the zero profile
(`Packet.toSchwartz_eq_zero`), so a nonzero value *proves* the mode is in `S`. -/
theorem elt_ne_zero_of_toSchwartz (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ)
    {η : EuclideanSpace ℝ (Fin d)} (h : (P.Φ k).toSchwartz hτ η ≠ 0) : P.elt hτ ≠ 0 := by
  refine elt_ne_zero hτ P ⟨k, ?_, GaussProfile.toVel_ne_zero_of_toSchwartz_apply hτ _ h⟩
  by_contra hk
  exact h (by rw [toSchwartz_eq_zero hτ P hk, SchwartzMap.zero_apply])

/-- The velocity-side form of `elt_ne_zero_of_toSchwartz`. -/
theorem elt_ne_zero_of_toVel (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ)
    {v : EuclideanSpace ℝ (Fin d)} (h : (P.Φ k).toVel hτ v ≠ 0) : P.elt hτ ≠ 0 := by
  refine elt_ne_zero hτ P ⟨k, ?_, GaussProfile.toVel_ne_zero_of_apply hτ _ h⟩
  by_contra hk
  exact h (by rw [toVel_eq_zero hτ P hk, SchwartzMap.zero_apply])

/-- A packet whose profile family is nonzero somewhere on the velocity side has a nonzero
element. -/
theorem elt_ne_zero_of_toVel_ne (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ)
    (h : (P.Φ k).toVel hτ ≠ 0) : P.elt hτ ≠ 0 := by
  obtain ⟨η, hη⟩ := GaussProfile.exists_toSchwartz_ne_zero hτ (P.Φ k) h
  exact elt_ne_zero_of_toSchwartz hτ P k hη

/-- **Two packets whose profiles differ at one point have different elements.**  The widths need
not agree — only the ambient `CylinderL2 d d` does. -/
theorem elt_ne_elt (hτ : 0 < τ) (hτ' : 0 < τ') (P : Packet d τ) (Q : Packet d τ')
    (k : Fin d → ℤ) {η : EuclideanSpace ℝ (Fin d)}
    (h : (P.Φ k).toSchwartz hτ η ≠ (Q.Φ k).toSchwartz hτ' η) : P.elt hτ ≠ Q.elt hτ' := by
  intro he
  exact h (by
    rw [← srcCoeffIntegral_elt hτ P k η, ← srcCoeffIntegral_elt hτ' Q k η, he])

/-! ## The transport's coefficient, in closed form -/

/-- The witness field's symbol at one of its two modes: `Ê(e)_j = -i·e_j`, because `Ŵ ≡ 1` and
`ρ̂` is the indicator of `{ℓ₀, -ℓ₀}`. -/
theorem fieldSymbol_wit_of_mem_witT {ℓ₀ e : Fin d → ℤ} (he : e ∈ witT ℓ₀) (j : Fin d) :
    fieldSymbol (witW (d := d)) (witRho ℓ₀) e j = -Complex.I * (e j : ℂ) := by
  have h1 : witRho ℓ₀ e = 1 := by
    simp only [witT, Finset.mem_insert, Finset.mem_singleton] at he
    exact if_pos he
  rw [fieldSymbol_apply, h1, witW_apply]
  ring

/-- **The field–`𝒟ₜ` contraction.**  Summing `Ê(e)_j·i(η−t(k−e))_j` over the components collapses
the two `i`'s and the shift: the result is the real pairing `⟪e, η − t k⟫`, independent of `e`
except through the pairing itself.  This is `dtSymbol_shift` read at the transported frequency. -/
theorem sum_fieldSymbol_mul_dtSymbol {ℓ₀ e : Fin d → ℤ} (he : e ∈ witT ℓ₀) (t : ℝ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, fieldSymbol (witW (d := d)) (witRho ℓ₀) e j
        * dtSymbol t (k - e) (η - t • latticeToEuclidean e) j
      = ((inner ℝ (latticeToEuclidean e) (η - t • latticeToEuclidean k) : ℝ) : ℂ) := by
  have hsub : latticeToEuclidean (k - e)
      = latticeToEuclidean k - latticeToEuclidean e := by
    ext i
    simp [latticeToEuclidean_apply]
  have hshift : (η - t • latticeToEuclidean e) - t • latticeToEuclidean (k - e)
      = η - t • latticeToEuclidean k := by
    rw [hsub, smul_sub]
    abel
  have hterm : ∀ j : Fin d,
      fieldSymbol (witW (d := d)) (witRho ℓ₀) e j
          * dtSymbol t (k - e) (η - t • latticeToEuclidean e) j
        = ((latticeToEuclidean e j * (η - t • latticeToEuclidean k) j : ℝ) : ℂ) := by
    intro j
    rw [fieldSymbol_wit_of_mem_witT he j, dtSymbol_apply, hshift]
    have hI : -Complex.I * (e j : ℂ) * (Complex.I *
        (((η - t • latticeToEuclidean k) j : ℝ) : ℂ))
        = (-(Complex.I * Complex.I)) * ((e j : ℂ) *
          (((η - t • latticeToEuclidean k) j : ℝ) : ℂ)) := by ring
    rw [hI, Complex.I_mul_I]
    have hcast : ((e j : ℤ) : ℂ) = ((latticeToEuclidean e j : ℝ) : ℂ) := by
      rw [latticeToEuclidean_apply]
      push_cast
      ring
    rw [hcast]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Complex.ofReal_sum,
    real_inner_euclidean_eq_sum]

/-- **The transport's profile, in closed form.**

`L u = ∑_j 𝓕_{ε,j}(t, z+tv)·𝒟ₜ_j u` becomes, on the coefficient side,

`(L P)^_k(η) = ∑_{e ∈ {ℓ₀,−ℓ₀}} ⟪e, η − t k⟫ · P̂_{k−e}(η − t e)`,

with the *whole* `𝒟ₜ`/field contraction collapsed into the real pairing.  This is the identity
every nondegeneracy clause about `L` is read through, and the reason a single mode of the profile
set can be isolated: the summand at `e` vanishes as soon as `k − e` is outside the profile's mode
set.

Regime: every `d`, every `τ > 0`, **every real `t`**, every `ℓ₀`, every mode and frequency. -/
theorem toSchwartz_transport (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ((P.transport hτ t ℓ₀).Φ k).toSchwartz (half_pos hτ) η
      = ∑ e ∈ witT ℓ₀,
          ((inner ℝ (latticeToEuclidean e) (η - t • latticeToEuclidean k) : ℝ) : ℂ)
            * (P.Φ (k - e)).toSchwartz hτ (η - t • latticeToEuclidean e) := by
  classical
  have hstep : ((P.transport hτ t ℓ₀).Φ k).toSchwartz (half_pos hτ) η
      = ∑ j : Fin d, ∑ e ∈ witT ℓ₀,
          fieldSymbol (witW (d := d)) (witRho ℓ₀) e j
            * dtSymbol t (k - e) (η - t • latticeToEuclidean e) j
            * (P.Φ (k - e)).toSchwartz hτ (η - t • latticeToEuclidean e) := by
    rw [transport, sum_Φ, GaussProfile.finsetSum_toSchwartz_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fieldMul, sum_Φ, GaussProfile.finsetSum_toSchwartz_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [toSchwartz_modeChirp, dt, mulSymbol_Φ, GaussProfile.mulTemperate_toSchwartz_apply]
    ring
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_mul, sum_fieldSymbol_mul_dtSymbol he]

/-- **The field multiplication's profile, in closed form**: the field's two modes shift the
profile's mode set by `±ℓ₀` and translate the frequency by `∓tℓ₀`. -/
theorem toSchwartz_fieldMul (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ) (j : Fin d)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ((P.fieldMul hτ t ℓ₀ j).Φ k).toSchwartz (half_pos hτ) η
      = ∑ e ∈ witT ℓ₀, fieldSymbol (witW (d := d)) (witRho ℓ₀) e j
          * (P.Φ (k - e)).toSchwartz hτ (η - t • latticeToEuclidean e) := by
  rw [fieldMul, sum_Φ, GaussProfile.finsetSum_toSchwartz_apply]
  exact Finset.sum_congr rfl fun e _ => toSchwartz_modeChirp hτ P t _ e k η

/-! ## Isolating one field mode

Both closed forms are sums over the field's two conjugate modes `{ℓ₀, −ℓ₀}`.  At a mode `k` for
which `k + ℓ₀` is outside the profile's mode set the `−ℓ₀` summand vanishes outright, and a single
explicit product is left.  This is the measured reason the datum's profile mode set is
`{0, ±ℓ₀, ±2ℓ₀}` and the nondegeneracy is read at `k = 2ℓ₀`: there `k + ℓ₀ = 3ℓ₀` is off the set
while `k − ℓ₀ = ℓ₀` is on it. -/

/-- The transport at a mode whose `−ℓ₀` summand is annihilated by the profile's support. -/
theorem toSchwartz_transport_isolated (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) {ℓ₀ : Fin d → ℤ}
    (hne : ℓ₀ ≠ -ℓ₀) {k : Fin d → ℤ} (hk : k - -ℓ₀ ∉ P.S) (η : EuclideanSpace ℝ (Fin d)) :
    ((P.transport hτ t ℓ₀).Φ k).toSchwartz (half_pos hτ) η
      = ((inner ℝ (latticeToEuclidean ℓ₀) (η - t • latticeToEuclidean k) : ℝ) : ℂ)
          * (P.Φ (k - ℓ₀)).toSchwartz hτ (η - t • latticeToEuclidean ℓ₀) := by
  rw [toSchwartz_transport hτ P t ℓ₀ k η, witT, Finset.sum_pair hne,
    toSchwartz_eq_zero hτ P hk]
  simp

/-- The field multiplication at a mode whose `−ℓ₀` summand is annihilated by the profile's
support. -/
theorem toSchwartz_fieldMul_isolated (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) {ℓ₀ : Fin d → ℤ}
    (hne : ℓ₀ ≠ -ℓ₀) (j : Fin d) {k : Fin d → ℤ} (hk : k - -ℓ₀ ∉ P.S)
    (η : EuclideanSpace ℝ (Fin d)) :
    ((P.fieldMul hτ t ℓ₀ j).Φ k).toSchwartz (half_pos hτ) η
      = -Complex.I * (ℓ₀ j : ℂ)
          * (P.Φ (k - ℓ₀)).toSchwartz hτ (η - t • latticeToEuclidean ℓ₀) := by
  rw [toSchwartz_fieldMul hτ P t ℓ₀ j k η, witT, Finset.sum_pair hne,
    toSchwartz_eq_zero hτ P hk,
    fieldSymbol_wit_of_mem_witT (ℓ₀ := ℓ₀) (by simp [witT]) j]
  simp

end Packet

end LandauDamping.Nonlinear.Witness

end
