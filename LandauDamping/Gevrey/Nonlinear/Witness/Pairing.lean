import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Pairing
import LandauDamping.Gevrey.Nonlinear.Algebraic
import LandauDamping.Gevrey.Nonlinear.Witness.Packet

/-!
# P08 Stage C — a packet pairing read on the frequency side

`Nonlinear.calC` is an inner product in `CylinderL2 d d`.  Everything this repository knows about
the witness datum, however, lives on the **frequency side**: `Packet.srcCoeffIntegral_elt` gives
the mixed coefficient pointwise, and `Packet.toSchwartz_transport` gives the transport's profile in
closed form at every mode.  This module is the bridge — it turns `calC` at packet arguments into a
**finite sum of one-dimensional integrals of explicit profiles**.

## Why not `Packet.inner_elt`

`Packet.inner_elt` (`Witness/Packet.lean`) already pairs two packets, but it requires both at the
**same width** `τ`, and `calC` does not have that shape: it pairs `B w_α`, a packet of width `τ/2`,
against `B L w_α` and `L B w_α`, both of width `τ/2/2`.  `Packet.inner_elt_eq_sum_integral` below
is the cross-width replacement, and it is the more useful statement anyway, because its summands
are the profiles the datum is defined by rather than `L²` classes.

## The mode set the sum runs over

The sum is over `P.S`, the mode set of the **slot-one** packet, and never over `P.S ∩ Q.S`.  For
every transported object `Q.S` is strictly larger — the transport shifts the mode set by the field's
`{ℓ₀, −ℓ₀}` — and the extra modes are annihilated by slot one, whose profile vanishes there
(`Packet.toSchwartz_eq_zero`).  Stating it at `P.S` is what makes the five-term sum of the witness
computation come out at `witS ℓ₀` rather than at an intersection that would have to be computed.

## The normalization

`(2π)^d` sits on the **left**, multiplying the inner product, exactly where
`plancherel_inner_sourceNormalized` puts it.  No division and no `2π` appears in any profile, so
`MATH-P08-main-conditional`'s normalization convention is untouched by this module.

## Regime

Every `d`, every `τ, τ' > 0`, every pair (triple) of packets.  No summability or integrability
hypothesis: the mode sums are `Finset` sums and every profile is Schwartz.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

namespace Packet

variable {d : ℕ} {τ τ' : ℝ}

/-! ## The coefficient, a.e. in the frequency -/

/-- **The packet's `Lp`-based coefficient is its profile, a.e. in the frequency.**

`Packet.srcCoeffIntegral_elt` is the *pointwise* identity for the literal integral
`srcCoeffIntegral`; `srcCoeff` is the `Lp`-based object that `plancherel_inner_sourceNormalized` is
stated in, and the two agree only a.e.  The `L¹` hypothesis the bridge needs is the packet's own
fibre integrability, which is definitionally the shape asked for.

Regime: every `d`, every `τ > 0`, every packet, every mode. -/
theorem srcCoeff_ae_eq_toSchwartz (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ) :
    (fun η => srcCoeff d d (P.elt hτ) (k, η))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))]
        fun η => (P.Φ k).toSchwartz hτ η := by
  refine (coeFn_srcCoeff_eq_srcCoeffIntegral d d (P.elt hτ) k
    (integrable_fiberCoeff_elt hτ P k)).trans ?_
  exact Filter.Eventually.of_forall fun η => srcCoeffIntegral_elt hτ P k η

/-! ## Integrability of a mixed profile product -/

/-- The product of one packet's conjugated profile with another's is integrable — the side
condition every `integral_sub` and `integral_ofReal` below asks for.  The widths need not
agree. -/
theorem integrable_conj_mul_toSchwartz (hτ : 0 < τ) (hτ' : 0 < τ') (P : Packet d τ)
    (Q : Packet d τ') (k : Fin d → ℤ) :
    Integrable (fun η => conj ((P.Φ k).toSchwartz hτ η) * (Q.Φ k).toSchwartz hτ' η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hg : Integrable (fun η => (Q.Φ k).toSchwartz hτ' η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := ((Q.Φ k).toSchwartz hτ').integrable
  have hmeas : AEStronglyMeasurable (fun η => conj ((P.Φ k).toSchwartz hτ η))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Complex.continuous_conj.comp ((P.Φ k).toSchwartz hτ).continuous).aestronglyMeasurable
  have hbd : ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖conj ((P.Φ k).toSchwartz hτ η)‖
        ≤ (SchwartzMap.seminorm ℂ 0 0) ((P.Φ k).toSchwartz hτ) := by
    refine Filter.Eventually.of_forall fun η => ?_
    rw [RCLike.norm_conj]
    exact SchwartzMap.norm_le_seminorm ℂ ((P.Φ k).toSchwartz hτ) η
  exact hg.bdd_mul hmeas hbd

/-! ## The pairing as a mode sum -/

/-- **`eq:P08-plancherel` at packet data.**  The source-normalized Plancherel identity, with both
coefficients replaced by the packets' profiles.

Regime: every `d`, every `τ, τ' > 0`, every pair of packets. -/
theorem tsum_integral_pairing (hτ : 0 < τ) (hτ' : 0 < τ') (P : Packet d τ) (Q : Packet d τ') :
    ((((2 * Real.pi) ^ d : ℝ)) : ℂ) * (inner ℂ (P.elt hτ) (Q.elt hτ') : ℂ)
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
          conj ((P.Φ k).toSchwartz hτ η) * (Q.Φ k).toSchwartz hτ' η := by
  rw [← plancherel_inner_sourceNormalized (P.elt hτ) (Q.elt hτ')]
  refine tsum_congr fun k => integral_congr_ae ?_
  filter_upwards [srcCoeff_ae_eq_toSchwartz hτ P k, srcCoeff_ae_eq_toSchwartz hτ' Q k] with η h1 h2
  rw [h1, h2]

/-- **The cross-width pairing, as a finite sum over slot one's mode set.**

This is the replacement for `Packet.inner_elt` at unequal widths.  The sum is over `P.S` and not
over `P.S ∩ Q.S`: off `P.S` the first factor vanishes, so the summand is `0` pointwise.

Regime: every `d`, every `τ, τ' > 0`, every pair of packets. -/
theorem inner_elt_eq_sum_integral (hτ : 0 < τ) (hτ' : 0 < τ') (P : Packet d τ)
    (Q : Packet d τ') :
    ((((2 * Real.pi) ^ d : ℝ)) : ℂ) * (inner ℂ (P.elt hτ) (Q.elt hτ') : ℂ)
      = ∑ k ∈ P.S, ∫ η : EuclideanSpace ℝ (Fin d),
          conj ((P.Φ k).toSchwartz hτ η) * (Q.Φ k).toSchwartz hτ' η := by
  classical
  rw [tsum_integral_pairing hτ hτ' P Q]
  refine tsum_eq_sum fun k hk => ?_
  have h0 : (P.Φ k).toSchwartz hτ = 0 := toSchwartz_eq_zero hτ P hk
  simp only [h0, SchwartzMap.zero_apply, map_zero, zero_mul, integral_zero]

/-- **`eq:P08-Cdef` on the frequency side.**  `calC` at packet arguments is a finite sum of
one-dimensional integrals of explicit profiles:

`(2π)^d·𝒞 = ∑_{k ∈ S} ∫ conj(P̂_k(η))·(Q̂_k(η) − R̂_k(η)) dη`.

The three packets may have three different widths, which is what `calC` needs: `B w_α` has width
`τ/2` while `B L w_α` and `L B w_α` have width `τ/2/2`.

Regime: every `d`, every `τ₁, τ₂, τ₃ > 0`, every triple of packets. -/
theorem calC_eq_sum_integral {τ₁ τ₂ τ₃ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (h₃ : 0 < τ₃)
    (P : Packet d τ₁) (Q : Packet d τ₂) (R : Packet d τ₃) :
    ((((2 * Real.pi) ^ d : ℝ)) : ℂ) * calC (P.elt h₁) (Q.elt h₂) (R.elt h₃)
      = ∑ k ∈ P.S, ∫ η : EuclideanSpace ℝ (Fin d),
          conj ((P.Φ k).toSchwartz h₁ η)
            * ((Q.Φ k).toSchwartz h₂ η - (R.Φ k).toSchwartz h₃ η) := by
  classical
  rw [calC, inner_sub_right, mul_sub, inner_elt_eq_sum_integral h₁ h₂ P Q,
    inner_elt_eq_sum_integral h₁ h₃ P R, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_sub (integrable_conj_mul_toSchwartz h₁ h₂ P Q k)
    (integrable_conj_mul_toSchwartz h₁ h₃ P R k)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => (mul_sub _ _ _).symm)

end Packet

end

end LandauDamping.Nonlinear.Witness
