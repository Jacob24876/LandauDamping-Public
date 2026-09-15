import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.PacketOps
import LandauDamping.Gevrey.Nonlinear.DtBridge
import LandauDamping.Gevrey.Nonlinear.Main.Functionals

/-!
# P08 Stage C, slice S5 — the regularity classes `MainData` adds

`Nonlinear.decomposition_composed` carries only naming equations; `Nonlinear.MainData` carries
eight further hypothesis classes on top of them, and nothing in the repository discharged any of
them at explicit data. This module discharges all eight at a Gaussian packet:

| `MainData` fields | discharged by |
|---|---|
| `hmomf`, `hmomg`, `hmomLg`, `hmomSepsLg` | `Packet.integrable_pow_mul_norm_fiberCoeff_elt` |
| `hmeasf`, `hmeasg`, `hmeasLg`, `hmeasSepsLg` | `Packet.aestronglyMeasurable_fiberCoeff_elt` |
| `hmeasu`, `hmeasw` | `Packet.measurable_srcCoeffIntegral_elt` |
| `hmemE`, `hmemD` | `Packet.memLp_energyFamily_elt`, `Packet.memLp_dissipFamily_elt` |
| `hsumE`, `hsumD` | `Packet.summable_fiberL2_energyFamily_elt`, `…_dissipFamily_elt` |

## The mechanism, in one line

Every one of them reduces to the same fact: **the packet's `k`-th fibre is a Schwartz map, and the
Sobolev–Gevrey weight times the source transform of `v^β` times that fibre is again the Schwartz
map of a Gaussian profile.** The first half is `Packet.fiberCoeff_elt` (slice S4), the second is
`GaussProfile.velMul` followed by `GaussProfile.weight` (slice S6 and `AnalysisBase`) — the weight
is **not** a temperate multiplier when `lam ≠ 0`, and only the Gaussian absorbs it.

## Regime

Every `d`, every `τ > 0`, every packet, every multi-index `β`, every moment order `p`. Arbitrary
`σ` and arbitrary Gevrey radius `lam`, in both signs; the only parameter restriction is
`0 ≤ s < 2`, inherited from `AnalysisBase`'s Schwartz-membership range for the weight times a
Gaussian.

The two `Summable`s are **finite sums**: the packet's fibre vanishes off its mode set, so the
`ℓ²_k` family has finite support and `summable_of_ne_finset_zero` applies. No decay in `k` is
needed or claimed.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ} {τ : ℝ}

/-! ## The source transform only sees the a.e. class

`Nonlinear.srcFourier_congr_ae` (`Gevrey/Nonlinear/DtBridge.lean`) already says this, and it is
what lets a statement about the packet's fibre — an `L²` class, hence only a.e. determined — be
turned into a pointwise statement about the *Schwartz map* the mode carries. It is reused, not
restated. -/

namespace Packet

/-! ## V30 — velocity moments and measurability of the fibres -/

/-- **V30.** Every velocity moment of the packet's fibre is integrable, because the fibre is a
Schwartz map. This is `ass:P08-R`(Rb), and it discharges `hmomf`, `hmomg`, `hmomLg` and
`hmomSepsLg` at every order `p` (in particular at every `p ≤ m`, so **`m` is arbitrary**). -/
theorem integrable_pow_mul_norm_fiberCoeff_elt (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ)
    (p : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff (P.elt hτ) k v‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine (SchwartzMap.integrable_pow_mul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    ((P.Φ k).toVel hτ) p).congr ?_
  filter_upwards [fiberCoeff_elt hτ P k] with v hv
  rw [hv]

/-- **V30, the measurability half.** Discharges `hmeasf`, `hmeasg`, `hmeasLg`, `hmeasSepsLg`. -/
theorem aestronglyMeasurable_fiberCoeff_elt (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ) :
    AEStronglyMeasurable (fiberCoeff (P.elt hτ) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (((P.Φ k).toVel hτ).continuous.aestronglyMeasurable).congr (fiberCoeff_elt hτ P k).symm

/-! ## V31 — measurability of the mixed coefficient -/

/-- **V31.** The packet's mixed coefficient at a fixed mode *is* a Schwartz map
(`Packet.srcCoeffIntegral_elt`), hence continuous, hence measurable. Discharges `hmeasu` and
`hmeasw`. -/
theorem measurable_srcCoeffIntegral_elt (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ) :
    Measurable (srcCoeffIntegral d d (P.elt hτ) k) := by
  have hfun : srcCoeffIntegral d d (P.elt hτ) k = ⇑((P.Φ k).toSchwartz hτ) :=
    funext (srcCoeffIntegral_elt hτ P k)
  rw [hfun]
  exact ((P.Φ k).toSchwartz hτ).continuous.measurable

/-! ## V32 — the energy and dissipation families are `L²`, summably -/

/-- The transform of `v^β` times the packet's fibre is the Schwartz map of the `v^β`-image packet,
**pointwise in `η`** — the step that converts an `L²`-class statement into a Schwartz one. -/
theorem srcFourierVelocityMul_fiberCoeff_elt (hτ : 0 < τ) (P : Packet d τ) (β : Fin d → ℕ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcFourierVelocityMul β (fiberCoeff (P.elt hτ) k) η
      = ((P.velMul β).Φ k).toSchwartz hτ η := by
  have hae : (fun v : EuclideanSpace ℝ (Fin d) =>
        velocityMonomial β v * fiberCoeff (P.elt hτ) k v)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))]
        fun v => velMulCLM β ((P.Φ k).toVel hτ) v := by
    filter_upwards [fiberCoeff_elt hτ P k] with v hv
    rw [hv, velMulCLM_apply]
    rfl
  rw [srcFourierVelocityMul_apply, srcFourier_congr_ae hae η, velMul_Φ]
  exact GaussProfile.srcFtCLM_velMulCLM_toVel_apply hτ β (P.Φ k) η

/-- The `𝖤`-family of `eq:P08-Efunctional` at a packet **is** the Schwartz map of the weighted
`v^β`-image packet, pointwise. -/
theorem energyFamily_elt_apply (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (β : Fin d → ℕ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    energyFamily σ lam s (P.elt hτ) β k η
      = (((P.velMul β).weight hτ (σ + 1) lam s hs0 hs2).Φ k).toSchwartz (half_pos hτ) η := by
  rw [energyFamily, weightedVelocityField_apply, srcFourierVelocityMul_fiberCoeff_elt, one_mul,
    weight_Φ]
  exact (GaussProfile.weight_toSchwartz_apply (σ + 1) lam s hs0 hs2 hτ k
    ((P.velMul β).Φ k) η).symm

/-- The `𝖣`-family of `eq:P08-Dfunctional` at a packet, likewise — through
`sobolevGevreyWeight_half_split`, which is what turns the extra `⟨k,η⟩^{s/2}` into a weight at the
shifted Sobolev exponent `σ + 1 + s/2`. -/
theorem dissipFamily_elt_apply (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (β : Fin d → ℕ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    dissipFamily σ lam s (P.elt hτ) β k η
      = (((P.velMul β).weight hτ (σ + 1 + s / 2) lam s hs0 hs2).Φ k).toSchwartz
          (half_pos hτ) η := by
  rw [dissipFamily, weightedVelocityField_apply, srcFourierVelocityMul_fiberCoeff_elt,
    ← sobolevGevreyWeight_half_split, weight_Φ]
  exact (GaussProfile.weight_toSchwartz_apply (σ + 1 + s / 2) lam s hs0 hs2 hτ k
    ((P.velMul β).Φ k) η).symm

/-- **V32.** Every member of the `𝖤`-family is `L²` in the velocity frequency, at **arbitrary
Gevrey radius `lam`**. Discharges `hmemE`. -/
theorem memLp_energyFamily_elt (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (β : Fin d → ℕ) (k : Fin d → ℤ) :
    MemLp (energyFamily σ lam s (P.elt hτ) β k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hfun : energyFamily σ lam s (P.elt hτ) β k
      = ⇑((((P.velMul β).weight hτ (σ + 1) lam s hs0 hs2).Φ k).toSchwartz (half_pos hτ)) :=
    funext (energyFamily_elt_apply hτ P σ lam s hs0 hs2 β k)
  rw [hfun]
  exact SchwartzMap.memLp _ 2 _

/-- **V32, the `𝖣` half.** Discharges `hmemD`. -/
theorem memLp_dissipFamily_elt (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (β : Fin d → ℕ) (k : Fin d → ℤ) :
    MemLp (dissipFamily σ lam s (P.elt hτ) β k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hfun : dissipFamily σ lam s (P.elt hτ) β k
      = ⇑((((P.velMul β).weight hτ (σ + 1 + s / 2) lam s hs0 hs2).Φ k).toSchwartz
          (half_pos hτ)) :=
    funext (dissipFamily_elt_apply hτ P σ lam s hs0 hs2 β k)
  rw [hfun]
  exact SchwartzMap.memLp _ 2 _

/-- Off the packet's mode set the `𝖤`-family vanishes identically — the fact that makes the
`ℓ²_k` sums finite. -/
theorem energyFamily_elt_eq_zero (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (β : Fin d → ℕ) {k : Fin d → ℤ} (hk : k ∉ P.S) :
    energyFamily σ lam s (P.elt hτ) β k = 0 := by
  have hz : (((P.velMul β).weight hτ (σ + 1) lam s hs0 hs2).Φ k).toSchwartz (half_pos hτ) = 0 :=
    toSchwartz_eq_zero (half_pos hτ) ((P.velMul β).weight hτ (σ + 1) lam s hs0 hs2) hk
  funext η
  rw [energyFamily_elt_apply hτ P σ lam s hs0 hs2 β k η, hz, SchwartzMap.zero_apply]
  rfl

/-- Off the packet's mode set the `𝖣`-family vanishes identically. -/
theorem dissipFamily_elt_eq_zero (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (β : Fin d → ℕ) {k : Fin d → ℤ} (hk : k ∉ P.S) :
    dissipFamily σ lam s (P.elt hτ) β k = 0 := by
  have hz : (((P.velMul β).weight hτ (σ + 1 + s / 2) lam s hs0 hs2).Φ k).toSchwartz
      (half_pos hτ) = 0 :=
    toSchwartz_eq_zero (half_pos hτ) ((P.velMul β).weight hτ (σ + 1 + s / 2) lam s hs0 hs2) hk
  funext η
  rw [dissipFamily_elt_apply hτ P σ lam s hs0 hs2 β k η, hz, SchwartzMap.zero_apply]
  rfl

/-- **V32, the summability half for `𝖤`.** A finite sum, not a decay estimate. Discharges
`hsumE`. -/
theorem summable_fiberL2_energyFamily_elt (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) (β : Fin d → ℕ) :
    Summable fun k : Fin d → ℤ => fiberL2 (energyFamily σ lam s (P.elt hτ) β) k ^ 2 := by
  refine summable_of_ne_finset_zero (s := P.S) fun k hk => ?_
  rw [fiberL2, energyFamily_elt_eq_zero hτ P σ lam s hs0 hs2 β hk, eLpNorm_zero]
  norm_num

/-- **V32, the summability half for `𝖣`.** Discharges `hsumD`. -/
theorem summable_fiberL2_dissipFamily_elt (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) (β : Fin d → ℕ) :
    Summable fun k : Fin d → ℤ => fiberL2 (dissipFamily σ lam s (P.elt hτ) β) k ^ 2 := by
  refine summable_of_ne_finset_zero (s := P.S) fun k hk => ?_
  rw [fiberL2, dissipFamily_elt_eq_zero hτ P σ lam s hs0 hs2 β hk, eLpNorm_zero]
  norm_num

end Packet

end

end LandauDamping.Nonlinear.Witness
