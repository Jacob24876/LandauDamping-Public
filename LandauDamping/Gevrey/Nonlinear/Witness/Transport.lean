import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.PacketAlgebra
import LandauDamping.Gevrey.Nonlinear.Witness.Drift

/-!
# P08 Stage C, slice S11b — the transport `L` on a finite-mode Gaussian packet

`Nonlinear.MainData` names its objects by four shapes.  Slice S6 closed the packet class under
three of them; the fourth, the transport

`L u (z, v) = ∑_j 𝓕_{ε,j}(t, z + t·v) · 𝒟ₜ_j u (z, v)`,

is the blueprint's item **V33(d)** and was filed as `MATH-P08-witness-transport` rather than
built.  This module builds it.  It is the prerequisite of `MainData`'s `hLg`, `hLw`, `hLBWfield`
and `hFw`, hence of the datum itself.

## Why the class survives the transport, and what it costs

The transported field is `fieldOfCoeff Ê (x + torusShift (t·v))`.  Two landed facts turn that into
something the packet class can absorb:

* `UnitAddTorus.mFourier_apply_add` and `mFourier_torusShift` split the character of the field's
  mode `e` into a **position** factor `e_e(x)` — which shifts the packet's mode set by `e` — and a
  **velocity chirp** `e^{i t⟪e, v⟫}`, with no `2π`;
* `AnalysisBase`'s `srcFtCLM_chirpMul` turns that chirp into a **translation** of the Fourier-side
  profile by `t·e`, and `GaussProfile.translate` absorbs the translation at the price `τ ↦ τ/2`.

So the transport costs exactly one halving of the Gaussian width and shifts the mode set by the
field's mode set `T = {ℓ₀, −ℓ₀}`.  `0 ∉ T` is forced (`fieldSymbol_zero`), which is what makes the
mode shift nontrivial and is the reason the profile mode set has to be closed enough to absorb it.

`𝒟ₜ` contributes **no** chirp: `dtSymbol t k η j = i(η − t k)_j` is a temperate multiplier, so
`Packet.dt` is width-preserving and the transport applies `Packet.dt` first and the field second.

## Regime

Every `d`, every `τ > 0`, every real `t` of either sign and any size (gate **G-T(a)**), every
`ℓ₀` — including `ℓ₀ = 0`, where the field is identically `0` and the transport image is the zero
packet.  Nothing here inspects the size of `t`: it enters only as the scalar in the translation
vector `t·ℓ₀`.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier InnerProductSpace SchwartzMap

noncomputable section

namespace CylinderFourier

namespace GaussProfile

variable {n : ℕ} {τ : ℝ}

/-- **The velocity side of `GaussProfile.translate`**: translating the Fourier-side profile by `c`
multiplies its velocity function by the chirp `e^{i⟪c, v⟫}`.  This is `srcFtCLM_chirpMul` read
backwards through the injectivity of the source transform. -/
theorem toVel_translate (hτ : 0 < τ) (c : EuclideanSpace ℝ (Fin n)) (P : GaussProfile n τ) :
    (P.translate hτ c).toVel (half_pos hτ) = chirpMulCLM c (P.toVel hτ) := by
  have h : srcFtCLM n (chirpMulCLM c (P.toVel hτ))
      = (P.translate hτ c).toSchwartz (half_pos hτ) := by
    ext η
    rw [srcFtCLM_chirpMul, GaussProfile.srcFtCLM_toVel, translate_toSchwartz_apply]
  rw [GaussProfile.toVel, ← h, ← srcFtCLE_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The pointwise form of `toVel_translate`. -/
theorem toVel_translate_apply (hτ : 0 < τ) (c : EuclideanSpace ℝ (Fin n)) (P : GaussProfile n τ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (P.translate hτ c).toVel (half_pos hτ) v = chirp c v * P.toVel hτ v := by
  rw [toVel_translate, chirpMulCLM_apply]

end GaussProfile

end CylinderFourier

namespace LandauDamping.Nonlinear.Witness

variable {d : ℕ} {τ : ℝ}

namespace Packet

/-! ## One field mode: a position shift and a velocity chirp -/

/-- **The image of a packet under `c · e_e(x) · e^{i t⟪e, v⟫}`**, at the price `τ ↦ τ/2`.

The position character shifts the mode set by `e`; the velocity chirp translates the Fourier-side
profile by `t·e`, which `GaussProfile.translate` absorbs.  This is the single-mode building block
of the transport. -/
def modeChirp (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (c : ℂ) (e : Fin d → ℤ) :
    Packet d (τ / 2) where
  S := P.S.image fun ℓ => e + ℓ
  Φ := fun k => ((P.Φ (k - e)).translate hτ (t • latticeToEuclidean e)).constMul c
  hsupp := by
    intro k hk
    have hke : k - e ∉ P.S := by
      intro hmem
      exact hk (Finset.mem_image.mpr ⟨k - e, hmem, by ring⟩)
    have h0 : (P.Φ (k - e)).mu = 0 := P.hsupp _ hke
    funext η
    change c * (((Real.exp (τ * ‖t • latticeToEuclidean e‖ ^ 2) : ℝ) : ℂ)
        * (P.Φ (k - e)).mu (η - t • latticeToEuclidean e)
        * ((Real.exp (-(τ / 2) * ‖η - (2 : ℝ) • (t • latticeToEuclidean e)‖ ^ 2) : ℝ) : ℂ))
      = (0 : EuclideanSpace ℝ (Fin d) → ℂ) η
    rw [congrFun h0 (η - t • latticeToEuclidean e)]
    simp

@[simp] theorem modeChirp_S (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (c : ℂ) (e : Fin d → ℤ) :
    (P.modeChirp hτ t c e).S = P.S.image fun ℓ => e + ℓ := rfl

@[simp] theorem modeChirp_Φ (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (c : ℂ) (e k : Fin d → ℤ) :
    (P.modeChirp hτ t c e).Φ k
      = ((P.Φ (k - e)).translate hτ (t • latticeToEuclidean e)).constMul c := rfl

/-- **The coefficient of a chirped mode image**, pointwise in `(k, η)`: the mode is shifted back
by `e` and the frequency is translated by `t·e`. -/
theorem toSchwartz_modeChirp (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (c : ℂ) (e k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ((P.modeChirp hτ t c e).Φ k).toSchwartz (half_pos hτ) η
      = c * (P.Φ (k - e)).toSchwartz hτ (η - t • latticeToEuclidean e) := by
  rw [modeChirp_Φ, GaussProfile.constMul_toSchwartz_apply,
    GaussProfile.translate_toSchwartz_apply]

/-- The velocity function of a chirped mode image. -/
theorem toVel_modeChirp (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (c : ℂ) (e k : Fin d → ℤ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((P.modeChirp hτ t c e).Φ k).toVel (half_pos hτ) v
      = c * (chirp (t • latticeToEuclidean e) v * (P.Φ (k - e)).toVel hτ v) := by
  rw [modeChirp_Φ, GaussProfile.toVel_constMul, GaussProfile.toVel_translate_apply]

/-- **The defining certificate of `Packet.modeChirp`.**  Its element is the packet's element times
the transported character of the mode `e`, with the constant `c` in front. -/
theorem coeFn_modeChirp (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (c : ℂ) (e : Fin d → ℤ) :
    (((P.modeChirp hτ t c e).elt (half_pos hτ) : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p =>
        c * UnitAddTorus.mFourier e (p.1 + torusShift (t • p.2))
          * ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) p := by
  classical
  have hinj : Set.InjOn (fun ℓ : Fin d → ℤ => e + ℓ) P.S := fun a _ b _ hab => by
    simpa using hab
  filter_upwards [coeFn_elt (half_pos hτ) (P.modeChirp hτ t c e), coeFn_elt hτ P] with p h1 h2
  rw [h1, h2, modeChirp_S, Finset.sum_image hinj]
  have hchirp : UnitAddTorus.mFourier e (torusShift (t • p.2))
      = chirp (t • latticeToEuclidean e) p.2 := by
    rw [mFourier_torusShift, chirp, real_inner_smul_left, real_inner_smul_right]
  rw [mFourier_apply_add, hchirp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [toVel_modeChirp, UnitAddTorus.mFourier_add]
  have hsub : e + ℓ - e = ℓ := by ring
  rw [hsub]
  ring

/-! ## The field's two modes -/

/-- The witness field's mode set `T = {ℓ₀, −ℓ₀}`.  `0 ∉ T` is forced by `fieldSymbol_zero`. -/
def witT (ℓ₀ : Fin d → ℤ) : Finset (Fin d → ℤ) := {ℓ₀, -ℓ₀}

/-- **Multiplication by the `j`-th component of the transported witness field**, at the price
`τ ↦ τ/2`: the finite sum over the field's two conjugate modes of the chirped mode images. -/
def fieldMul (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ) (j : Fin d) :
    Packet d (τ / 2) :=
  Packet.sum (witT ℓ₀) fun e =>
    P.modeChirp hτ t (fieldSymbol (witW (d := d)) (witRho ℓ₀) e j) e

/-- **The defining certificate of `Packet.fieldMul`** — the shape `MainData`'s `hFw` states, and
the summand of the shape its `hLg`, `hLw` and `hLBWfield` state. -/
theorem coeFn_fieldMul (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ) (j : Fin d) :
    (((P.fieldMul hτ t ℓ₀ j).elt (half_pos hτ) : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p =>
        Background.fieldOfCoeff (fieldSymbol (witW (d := d)) (witRho ℓ₀))
            (p.1 + torusShift (t • p.2)) j
          * ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) p := by
  classical
  have hsum : (P.fieldMul hτ t ℓ₀ j).elt (half_pos hτ)
      = ∑ e ∈ witT ℓ₀,
        (P.modeChirp hτ t (fieldSymbol (witW (d := d)) (witRho ℓ₀) e j) e).elt (half_pos hτ) :=
    elt_sum (half_pos hτ) _ _
  rw [hsum]
  have hterms := coeFn_finset_sum
    (fun e : Fin d → ℤ =>
      (P.modeChirp hτ t (fieldSymbol (witW (d := d)) (witRho ℓ₀) e j) e).elt (half_pos hτ))
    (fun e p => fieldSymbol (witW (d := d)) (witRho ℓ₀) e j
      * UnitAddTorus.mFourier e (p.1 + torusShift (t • p.2))
      * ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) p)
    (fun e => coeFn_modeChirp hτ P t _ e) (witT ℓ₀)
  filter_upwards [hterms] with p hp
  rw [hp, Background.fieldOfCoeff_apply_eq_torusSynthesis (summable_norm_fieldSymbol_wit ℓ₀),
    Background.torusSynthesis,
    tsum_eq_sum (s := witT ℓ₀) fun l hl => by
      rw [fieldSymbol_wit_eq_zero ℓ₀ l (fun h => hl (by simp [witT, h]))
        (fun h => hl (by simp [witT, h]))]
      change UnitAddTorus.mFourier l _ * (0 : ℂ) = 0
      rw [mul_zero], Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

/-! ## The transport -/

/-- **The transport `L`**, the fourth naming shape of `Nonlinear.MainData`:
`L u = ∑_j 𝓕_{ε,j}(t, z + t·v) · 𝒟ₜ_j u`, at the price `τ ↦ τ/2`.

This is the blueprint's **V33(d)**, and it closes the register entry
`MATH-P08-witness-transport`.  Regime: **arbitrary `t`** (gate G-T(a)), arbitrary `ℓ₀`. -/
def transport (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ) : Packet d (τ / 2) :=
  Packet.sum Finset.univ fun j : Fin d => (P.dt t j).fieldMul hτ t ℓ₀ j

/-- **The defining certificate of `Packet.transport`** — `MainData`'s `hLg`, `hLw` and
`hLBWfield`, verbatim, with `𝒟ₜ_j u` realized as `Packet.dt`. -/
theorem coeFn_transport (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ) :
    (((P.transport hτ t ℓ₀).elt (half_pos hτ) : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p =>
        ∑ j, Background.fieldOfCoeff (fieldSymbol (witW (d := d)) (witRho ℓ₀))
            (p.1 + torusShift (t • p.2)) j
          * (((P.dt t j).elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) p := by
  classical
  have hsum : (P.transport hτ t ℓ₀).elt (half_pos hτ)
      = ∑ j : Fin d, ((P.dt t j).fieldMul hτ t ℓ₀ j).elt (half_pos hτ) :=
    elt_sum (half_pos hτ) _ _
  rw [hsum]
  exact coeFn_finset_sum
    (fun j : Fin d => ((P.dt t j).fieldMul hτ t ℓ₀ j).elt (half_pos hτ))
    (fun j p => Background.fieldOfCoeff (fieldSymbol (witW (d := d)) (witRho ℓ₀))
        (p.1 + torusShift (t • p.2)) j
      * (((P.dt t j).elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) p)
    (fun j => coeFn_fieldMul hτ (P.dt t j) t ℓ₀ j) Finset.univ

/-! ## The transport at the lift level, and the descent gates it feeds -/

/-- The lift of a chirped mode image. -/
theorem lift_modeChirp (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (c : ℂ) (e : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (P.modeChirp hτ t c e).lift (half_pos hτ) x v
      = c * UnitAddTorus.mFourier e (x + torusShift (t • v)) * P.lift hτ x v := by
  classical
  have hinj : Set.InjOn (fun ℓ : Fin d → ℤ => e + ℓ) P.S := fun a _ b _ hab => by
    simpa using hab
  have hchirp : UnitAddTorus.mFourier e (torusShift (t • v))
      = chirp (t • latticeToEuclidean e) v := by
    rw [mFourier_torusShift, chirp, real_inner_smul_left, real_inner_smul_right]
  rw [lift_apply, lift_apply, modeChirp_S, Finset.sum_image hinj, mFourier_apply_add, hchirp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [toVel_modeChirp, UnitAddTorus.mFourier_add]
  have hsub : e + ℓ - e = ℓ := by ring
  rw [hsub]
  ring

/-- The lift of the field-multiplied packet. -/
theorem lift_fieldMul (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ) (j : Fin d)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (P.fieldMul hτ t ℓ₀ j).lift (half_pos hτ) x v
      = Background.fieldOfCoeff (fieldSymbol (witW (d := d)) (witRho ℓ₀))
          (x + torusShift (t • v)) j * P.lift hτ x v := by
  classical
  rw [fieldMul, lift_sum,
    Background.fieldOfCoeff_apply_eq_torusSynthesis (summable_norm_fieldSymbol_wit ℓ₀),
    Background.torusSynthesis,
    tsum_eq_sum (s := witT ℓ₀) fun l hl => by
      rw [fieldSymbol_wit_eq_zero ℓ₀ l (fun h => hl (by simp [witT, h]))
        (fun h => hl (by simp [witT, h]))]
      change UnitAddTorus.mFourier l _ * (0 : ℂ) = 0
      rw [mul_zero], Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by rw [lift_modeChirp]; ring

/-- **The transport at the lift level** — the pointwise identity the drift gates consume, and the
one `MainData`'s `hLBw` is read through. -/
theorem lift_transport (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (P.transport hτ t ℓ₀).lift (half_pos hτ) x v
      = ∑ j, Background.fieldOfCoeff (fieldSymbol (witW (d := d)) (witRho ℓ₀))
          (x + torusShift (t • v)) j * (P.dt t j).lift hτ x v := by
  rw [transport, lift_sum]
  exact Finset.sum_congr rfl fun j _ => lift_fieldMul hτ (P.dt t j) t ℓ₀ j x v

/-- A packet's lift to the `2π` cover is a box lift of its own `L²` element. -/
theorem isBoxLift_boxLift (hτ : 0 < τ) (P : Packet d τ) :
    IsBoxLift (P.boxLift hτ) (P.elt hτ) :=
  ⟨fun q => P.lift hτ q.1 q.2, coeFn_elt_eq_lift hτ P, fun _ _ => rfl⟩

/-- **The skew integrand at a packet's lift is the lift of the transported packet.**

This is the identity `MainData`'s `hLBw` and `htransport` are read through: the drift field is the
free-transport pullback of the witness's field, and `𝒟ₜ` of the lift is the lift of `Packet.dt`,
so the product is exactly `Packet.transport`'s lift.

Regime: every `d`, every `τ > 0`, **every real `t`**, every `ℓ₀`. -/
theorem skewIntegrand_boxLift (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ)
    (y w : Geometry.X d) :
    RegularizedVP.skewIntegrand t (witFdrift t ℓ₀) (P.boxLift hτ) y w
      = (P.transport hτ t ℓ₀).lift (half_pos hτ) (Internal.TorusBox.boxToTorus y)
          (CoordSobolev.toEuclid d w) := by
  rw [lift_transport, RegularizedVP.skewIntegrand]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfield : ((witFdrift t ℓ₀ y w j : ℝ) : ℂ)
      = Background.fieldOfCoeff (fieldSymbol (witW (d := d)) (witRho ℓ₀))
          (Internal.TorusBox.boxToTorus y + torusShift (t • CoordSobolev.toEuclid d w)) j := by
    rw [witFdrift_apply, ofReal_witEfield, CylinderFourier.boxToTorus_add,
      map_smul]
  have hderiv : CoordSobolev.shiftedVelocityDeriv t (P.boxLift hτ) y w j
      = (P.dt t j).lift hτ (Internal.TorusBox.boxToTorus y) (CoordSobolev.toEuclid d w) := by
    have h := P.dtLiftFam_eq_shiftedVelocityDeriv hτ t j y (CoordSobolev.toEuclid d w)
    rw [(CoordSobolev.toEuclid d).symm_apply_apply w] at h
    rw [lift_dt]
    exact h.symm
  rw [hfield, hderiv]

end Packet

end LandauDamping.Nonlinear.Witness

end
