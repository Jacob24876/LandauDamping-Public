import Mathlib
import LandauDamping.Base.CoordSobolev.LeibnizProduct
import LandauDamping.Gevrey.Nonlinear.Witness.PacketOps
import LandauDamping.Gevrey.Nonlinear.DtBridge
import LandauDamping.RegularizedVP.SkewCancellation

/-!
# P08 Stage C, slice S7 — the packet's lift to the `2π`-cover

`Nonlinear.MainData` states half of its hypotheses not about the `L²` class but about a **lift**:
a function on `Geometry.X d × Geometry.X d` that represents the class and on which
`CoordSobolev.shiftedVelocityDeriv` — the honest differential operator `𝒟ₜ = ∇_v − t∇_z` — can act.
This module builds that lift for a Gaussian packet and discharges every hypothesis of `MainData`
that is stated at the lift rather than at the class.

| `MainData` field | discharged by |
|---|---|
| `hg`, `hgB` | `Packet.coeFn_elt_eq_lift` |
| `hper` | `zPeriodicLift_dtLift` (**arbitrary profile**, not just a packet) |
| `hGsmooth`, `hulift` | `Packet.contDiff_one_dtLift_lift`, `Packet.contDiff_boxLift` |
| `hDt`, `hDtwLift`, `hDtBLift` | `Packet.dtLiftFam_eq_shiftedVelocityDeriv` |
| `hDtg`, `hDtwEl`, `hDtBW` | `Packet.lift_dt` together with `Packet.coeFn_elt_eq_lift` |
| `hbridgew`, `hbridgeB` | `Packet.dtBridgeRegular_lift`, `Packet.dtBridgeRegular_velMul_lift` |
| `hureal` | `Packet.ae_im_boxLift_eq_zero`, at a `Packet.Real` packet |

## The `2π` cover, and why the period is derived rather than chosen

`RegularizedVP.ZPeriodicLift P u` is invariance of `u` under the `z`-shifts `Pi.single j P`.
`Nonlinear.dtLift` reads its position argument through `Internal.TorusBox.boxToTorus`, whose fibres
are exactly the `2π`-lattice shifts (`boxToTorus_add_twoPiShift`), so **every** `dtLift` is
`ZPeriodicLift (2 * Real.pi)` — no property of the profile is used. That is
`zPeriodicLift_dtLift`, and it is the reason `Gevrey/Nonlinear/Algebraic.lean` may fix the period
at `2π` rather than asserting it: register entry `MATH-P08-drift-period-cover`.

## The two legs of `𝒟ₜ`, and where the `2π` does *not* appear

`Nonlinear.shiftedVelocityDeriv_dtLift` splits `𝒟ₜ` of a lift into a velocity leg
(`CoordSobolev.euclidCoordDerivX` of the velocity slice) and a position leg
(`CoordSobolev.coordDerivX` of the position pullback). At a packet both are finite sums:
the velocity leg differentiates a Schwartz map, and the position leg differentiates
`e^{i⟪ℓ,y⟫}` and returns the clean factor `i ℓ_j` with **no `2π`** — the `boxToTorus`
normalization `x ↦ x/(2π)` is exactly what removes it
(`Nonlinear.coordDerivX_mFourier_boxToTorus_mul`).

## Regime

Every `d`, every `τ > 0`, every packet, **every `t`** (gate G-T(a): `t` is stated free — nothing
in the construction inspects its size or sign), every component `j`, every multi-index `γ`.

## Register

* `zPeriodicLift_dtLift` is the lemma `MATH-P08-drift-period-cover` names as its own closure.
* `Packet.dtBridgeRegular_lift` fires `MATH-P08-Seps-dtbundle` (jointly with the `DtEnvelope` half,
  which is not this slice's).
* `Packet.im_boxLift_eq_zero` is the **first consumer** of `AnalysisBase`'s
  `CylinderFourier.srcFtCLM_conj` (`srcFt (conj ∘ g) η = conj (srcFt g (-η))`), the velocity-side
  conjugation law that the register entry `MATH-P08-witness-conj-srcft` was filed for when it was
  measured absent from both repositories and from Mathlib. That entry stays open, narrowed: what
  it still covers is the survival of `Packet.Real` under `Packet.velMul` and under the transport,
  neither of which this slice needs.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier SchwartzMap LineDeriv

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ} {τ : ℝ}

/-! ## V41 — additivity of the cover map, in the unmixed spelling -/

/-- **V41.** `Internal.TorusBox.boxToTorus` is additive, with **both** summands read through the
cover.

⚠️ **The blueprint records additivity of `boxToTorus` as absent from both repositories, and it is
not.** `CylinderFourier.boxToTorus_add` (`Base/TorusLineDeriv/Multiplier.lean`) already proves it,
in the *mixed* spelling `boxToTorus (x + y) = boxToTorus x + torusShift (toEuclid d y)` that the
translation line of the multiplier engine consumes. So this is a two-line corollary of a landed
lemma, not a re-derivation: `torusShift (toEuclid d y)` and `boxToTorus y` are the same term, since
`toEuclid` is the identity on coordinates. -/
theorem boxToTorus_add_eq_add (x y : Geometry.X d) :
    Internal.TorusBox.boxToTorus (x + y)
      = Internal.TorusBox.boxToTorus x + Internal.TorusBox.boxToTorus y := by
  rw [CylinderFourier.boxToTorus_add x y]
  rfl

/-! ## V37 — the period of a lift is `2π`, for every profile -/

/-- **V37.** Every canonical lift is `2π`-periodic in the position block.

⚠️ **This is the lemma the register entry `MATH-P08-drift-period-cover` names as its own honest
closure**, and it is stated for an *arbitrary* profile `G`, not for the witness: the period is a
property of the cover `Internal.TorusBox.boxToTorus`, whose fibres are the `2π`-lattice shifts, and
of nothing else. `Gevrey/Nonlinear/Algebraic.lean` fixes `P = 2π` on `hper`/`hIBP`/`htransport`;
after this lemma that choice is derived rather than asserted.

Regime: every `d`, every profile `G`. -/
theorem zPeriodicLift_dtLift (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    RegularizedVP.ZPeriodicLift (2 * Real.pi) (dtLift G) := by
  intro z v j
  have hshift : (Pi.single j (2 * Real.pi) : Geometry.X d)
      = PeriodicBox.twoPiShift (Pi.single j (1 : ℤ)) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [PeriodicBox.twoPiShift, Pi.single_eq_same]
    · simp [PeriodicBox.twoPiShift, Pi.single_eq_of_ne hij]
  change G (Internal.TorusBox.boxToTorus (z + Pi.single j (2 * Real.pi))) _ = G _ _
  rw [hshift, Internal.TorusBox.boxToTorus_add_twoPiShift]

/-! ## The `𝒟ₜ` symbol on the velocity side -/

/-- **The multiplier picture and the differential-operator picture of `𝒟ₜ`, on one mode.**

Multiplying a Gaussian profile by the symbol `dtSymbol t ℓ · j = i(η − tℓ)_j` is, on the velocity
side, `∂_{v_j} − i t ℓ_j`. The `i η_j` half is `CylinderFourier.srcFtCLM_lineDeriv` (the exact
constant `i`, **no `2π`**); the `− t i ℓ_j` half is a constant multiple, because `dtSymbol` is
affine in `η` with `ℓ`-dependent constant term (`dtSymbol_eq_sub`).

Regime: every `t`, every `j`, every profile, every mode, every velocity. -/
theorem toVel_mulTemperate_dtSymbol (hτ : 0 < τ) (Q : GaussProfile d τ) (t : ℝ)
    (ℓ : Fin d → ℤ) (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    (Q.mulTemperate (fun η => dtSymbol t ℓ η j)
        (hasTemperateGrowth_dtSymbol t ℓ j)).toVel hτ v
      = CoordSobolev.euclidCoordDerivX j (fun v' => Q.toVel hτ v') v
        - (t : ℂ) * (Complex.I * ((ℓ j : ℝ) : ℂ)) * Q.toVel hτ v := by
  have hkey : (Q.mulTemperate (fun η => dtSymbol t ℓ η j)
        (hasTemperateGrowth_dtSymbol t ℓ j)).toVel hτ
      = ∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} (Q.toVel hτ)
        - ((t : ℂ) * (Complex.I * ((ℓ j : ℝ) : ℂ))) • Q.toVel hτ := by
    refine (srcFtCLE d).injective ?_
    ext η
    rw [srcFtCLE_apply, srcFtCLE_apply, GaussProfile.srcFtCLM_toVel,
      GaussProfile.mulTemperate_toSchwartz_apply, map_sub, map_smul]
    rw [SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul,
      srcFtCLM_lineDeriv j (Q.toVel hτ) η, GaussProfile.srcFtCLM_toVel, dtSymbol_eq_sub]
    ring
  have hv : ((Q.mulTemperate (fun η => dtSymbol t ℓ η j)
      (hasTemperateGrowth_dtSymbol t ℓ j)).toVel hτ) v
      = (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} (Q.toVel hτ)) v
        - ((t : ℂ) * (Complex.I * ((ℓ j : ℝ) : ℂ))) * Q.toVel hτ v := by
    rw [hkey, SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul]
  rw [hv, euclidCoordDerivX_schwartz j (Q.toVel hτ)]

namespace Packet

variable (hτ : 0 < τ) (P : Packet d τ)

/-! ## V36 — the lift -/

/-- **V36.** The packet's profile on the cylinder: the finite trigonometric sum with Schwartz
velocity coefficients that `Packet.coeFn_elt` already exhibits as a representative of `Packet.elt`.

This is `MainData`'s `G` (and, at a weighted packet, its `GB γ`). -/
def lift : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x v => ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v

theorem lift_apply (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    P.lift hτ x v = ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v := rfl

/-- **V36.** The packet's lift to the `2π`-cover, which is the carrier
`CoordSobolev.shiftedVelocityDeriv` acts on. This is `MainData`'s `ulift γ`. -/
def boxLift : Geometry.X d → Geometry.X d → ℂ := dtLift (P.lift hτ)

theorem boxLift_apply (y w : Geometry.X d) :
    P.boxLift hτ y w
      = ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y)
          * (P.Φ ℓ).toVel hτ (CoordSobolev.toEuclid d w) := rfl

/-- **V36.** The packet's `L²` element is represented by its lift — `MainData`'s `hg` and `hgB`
verbatim. -/
theorem coeFn_elt_eq_lift :
    ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => P.lift hτ p.1 p.2 :=
  coeFn_elt hτ P

/-- **V36, the period.** The packet's lift is `2π`-periodic in the position block — `MainData`'s
`hper`, at the packet. -/
theorem zPeriodicLift_boxLift :
    RegularizedVP.ZPeriodicLift (2 * Real.pi) (P.boxLift hτ) :=
  zPeriodicLift_dtLift (P.lift hτ)

/-- The lift of the `v^γ`-image of a packet is `v^γ` times the lift — the shape `MainData`'s
`hbridgew` states its bundle at. -/
theorem lift_velMul (γ : Fin d → ℕ) :
    (P.velMul γ).lift hτ = fun x v => velocityMonomial γ v * P.lift hτ x v := by
  funext x v
  rw [lift_apply, lift_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [velMul_Φ, GaussProfile.toVel_monomialMul, velMulCLM_apply]
  change UnitAddTorus.mFourier ℓ x * (velMonomial γ v * (P.Φ ℓ).toVel hτ v)
    = velocityMonomial γ v * (UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v)
  have hvm : velocityMonomial γ v = velMonomial γ v := rfl
  rw [hvm]
  ring

/-! ## V38 — smoothness of the lift -/

/-- **V38.** The packet's lift to the `2π`-cover is `C^∞` — `MainData`'s `hulift`.

Both legs are smooth for elementary reasons: the position leg is
`exp (i ⟪ℓ, ·⟫)` (`Internal.TorusBox.mFourier_boxToTorus`), a continuous linear functional
composed with `Complex.exp`, and the velocity leg is a Schwartz map composed with the change of
norm `CoordSobolev.toEuclid`. -/
theorem contDiff_boxLift : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (P.boxLift hτ)) := by
  have hfun : Function.uncurry (P.boxLift hτ)
      = fun p : Geometry.X d × Geometry.X d => ∑ ℓ ∈ P.S,
        Complex.exp (Complex.I * modeCLM ℓ p.1)
          * (P.Φ ℓ).toVel hτ (CoordSobolev.toEuclid d p.2) := by
    funext p
    change ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus p.1)
        * (P.Φ ℓ).toVel hτ (CoordSobolev.toEuclid d p.2) = _
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Internal.TorusBox.mFourier_boxToTorus, modeCLM_apply]
  rw [hfun]
  refine ContDiff.sum fun ℓ _ => ContDiff.mul ?_ ?_
  · exact Complex.contDiff_exp.comp
      (contDiff_const.mul (((modeCLM ℓ).contDiff).comp contDiff_fst))
  · exact (((P.Φ ℓ).toVel hτ).smooth ⊤).comp
      (((CoordSobolev.toEuclid d).toContinuousLinearMap.contDiff).comp contDiff_snd)

/-- **V38.** The `C^1` form, which is what `𝒟ₜ` is taken of — `MainData`'s `hGsmooth`. -/
theorem contDiff_one_dtLift_lift :
    ContDiff ℝ 1 (fun p : Geometry.X d × Geometry.X d => dtLift (P.lift hτ) p.1 p.2) :=
  (P.contDiff_boxLift hτ).of_le (by exact_mod_cast le_top)

/-! ## The two legs of `𝒟ₜ` at a packet -/

/-- **The velocity leg.** Differentiating the packet's velocity slice differentiates each mode's
Schwartz profile, with the position character as a constant. -/
theorem euclidCoordDerivX_lift (j : Fin d) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.euclidCoordDerivX j (fun v' => P.lift hτ x v') v
      = ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x
          * CoordSobolev.euclidCoordDerivX j (fun v' => (P.Φ ℓ).toVel hτ v') v := by
  have hdiff : ∀ ℓ : Fin d → ℤ, DifferentiableAt ℝ
      (fun v' => UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v') v :=
    fun ℓ => ((P.Φ ℓ).toVel hτ).differentiableAt.const_mul _
  rw [show (fun v' => P.lift hτ x v')
        = fun v' => ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v' from rfl,
    CoordSobolev.euclidCoordDerivX_sum j P.S _ v fun ℓ _ => hdiff ℓ]
  exact Finset.sum_congr rfl fun ℓ _ =>
    CoordSobolev.euclidCoordDerivX_const_mul j _ v ((P.Φ ℓ).toVel hτ).differentiableAt

/-- **The position leg, and the absence of the `2π`.** Differentiating the packet's position
pullback returns the clean factor `i ℓ_j` per mode — the `boxToTorus` normalization
`x ↦ x/(2π)` is exactly what removes the `2π` that the character `e^{2πi⟪ℓ,·⟫}` on `(ℝ/ℤ)^d`
would otherwise contribute. -/
theorem coordDerivX_lift (j : Fin d) (y : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.coordDerivX j
        (fun y' : Geometry.X d => P.lift hτ (Internal.TorusBox.boxToTorus y') v) y
      = ∑ ℓ ∈ P.S, Complex.I * ((ℓ j : ℝ) : ℂ)
          * (UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y) * (P.Φ ℓ).toVel hτ v) := by
  rw [show (fun y' : Geometry.X d => P.lift hτ (Internal.TorusBox.boxToTorus y') v)
        = fun y' : Geometry.X d => ∑ ℓ ∈ P.S,
          UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y') * (P.Φ ℓ).toVel hτ v from rfl,
    CoordSobolev.coordDerivX_finset_sum j P.S _ y fun ℓ _ =>
      (hasFDerivAt_mFourier_boxToTorus_mul ℓ ((P.Φ ℓ).toVel hτ v) y).differentiableAt]
  exact Finset.sum_congr rfl fun ℓ _ =>
    coordDerivX_mFourier_boxToTorus_mul ℓ ((P.Φ ℓ).toVel hτ v) j y

/-! ## V39 — the descended `𝒟ₜ` family -/

/-- **V39.** The descent to the torus of `𝒟ₜ` of the packet's lift, in the `j`-th component.

This is `MainData`'s `Dt j` (and, at the monomial- and weight-images, its `DtwLift γ j` and
`DtBLift γ j`). It is written as the honest difference of the two legs of `𝒟ₜ = ∇_v − t∇_z`,
so that `dtLiftFam_eq_shiftedVelocityDeriv` is a computation and not a definition. -/
def dtLiftFam (t : ℝ) (j : Fin d) :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x v => ∑ ℓ ∈ P.S,
    (UnitAddTorus.mFourier ℓ x
        * CoordSobolev.euclidCoordDerivX j (fun v' => (P.Φ ℓ).toVel hτ v') v
      - (t : ℂ) * (Complex.I * ((ℓ j : ℝ) : ℂ))
        * (UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v))

/-- **V39.** The descended family really is `𝒟ₜ` of the lift — `MainData`'s `hDt`, `hDtwLift` and
`hDtBLift`, at the packet.

Regime: **every `t`** (gate G-T(a)), every `j`, every point of the cover and every velocity. -/
theorem dtLiftFam_eq_shiftedVelocityDeriv (t : ℝ) (j : Fin d) (y : Geometry.X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    P.dtLiftFam hτ t j (Internal.TorusBox.boxToTorus y) v
      = CoordSobolev.shiftedVelocityDeriv t (dtLift (P.lift hτ)) y
          ((CoordSobolev.toEuclid d).symm v) j := by
  rw [shiftedVelocityDeriv_dtLift t (P.lift hτ) j y v, P.euclidCoordDerivX_lift hτ j _ v,
    P.coordDerivX_lift hτ j y v, dtLiftFam, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- **V39, the Fourier side.** The lift of the `𝒟ₜ`-packet (`Packet.dt`, the Fourier multiplier
with symbol `dtSymbol`) **is** the descended `𝒟ₜ` family of the lift.

This is the identity that makes the multiplier picture and the differential-operator picture the
same object, and with `Packet.coeFn_elt_eq_lift` it is what discharges `MainData`'s `hDtg`,
`hDtwEl` and `hDtBW`. -/
theorem lift_dt (t : ℝ) (j : Fin d) :
    (P.dt t j).lift hτ = P.dtLiftFam hτ t j := by
  funext x v
  rw [lift_apply, dtLiftFam]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [show (P.dt t j).Φ ℓ = (P.Φ ℓ).mulTemperate (fun η => dtSymbol t ℓ η j)
      (hasTemperateGrowth_dtSymbol t ℓ j) from rfl,
    toVel_mulTemperate_dtSymbol hτ (P.Φ ℓ) t ℓ j v]
  ring

/-! ## V38, the realness half -/

/-- **The conjugate symmetry of a real packet, moved to the velocity side.**

`Packet.Real` is a statement about the *symbols* `Φ_k`; what the lift's realness needs is the same
statement about the *velocity* functions `(Φ_k)^∨`, and getting from one to the other means
crossing the transform. `AnalysisBase`'s `CylinderFourier.srcFtCLM_conj` is what crosses it
(`srcFt (conj ∘ g) η = conj (srcFt g (-η))`, no constant and no `2π`); the Gaussian factor is real
and even, so it passes through untouched.

Regime: every packet satisfying `Packet.Real`, every mode, every velocity. -/
theorem toVel_neg_of_real {P : Packet d τ} (hτ : 0 < τ) (hP : P.Real) (k : Fin d → ℤ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (P.Φ (-k)).toVel hτ v = conj ((P.Φ k).toVel hτ v) := by
  have hsch : ∀ η : EuclideanSpace ℝ (Fin d),
      (P.Φ (-k)).toSchwartz hτ η = conj ((P.Φ k).toSchwartz hτ (-η)) := by
    intro η
    rw [GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply, hP.2 k η, map_mul,
      Complex.conj_ofReal, norm_neg]
  have hkey : (P.Φ (-k)).toVel hτ = conjCLM d ((P.Φ k).toVel hτ) := by
    refine (srcFtCLE d).injective ?_
    ext η
    rw [srcFtCLE_apply, srcFtCLE_apply, GaussProfile.srcFtCLM_toVel, srcFtCLM_conj,
      GaussProfile.srcFtCLM_toVel]
    exact hsch η
  rw [hkey, conjCLM_apply]

/-- **V38, the realness half.** A real packet's profile is invariant under complex conjugation:
the mode `ℓ` and the mode `-ℓ` are conjugate to one another, and `Packet.Real`'s symmetry of the
mode set pairs them off.

Both legs contribute: `UnitAddTorus.mFourier_neg` on the position side, and
`Packet.toVel_neg_of_real` — which is the one that needed the conjugation law — on the velocity
side. -/
theorem conj_lift {P : Packet d τ} (hτ : 0 < τ) (hP : P.Real) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : conj (P.lift hτ x v) = P.lift hτ x v := by
  classical
  rw [lift_apply, map_sum]
  refine Finset.sum_equiv (Equiv.neg (Fin d → ℤ)) (fun ℓ => (hP.1 ℓ).symm) fun ℓ _ => ?_
  change conj (UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v)
    = UnitAddTorus.mFourier (-ℓ) x * (P.Φ (-ℓ)).toVel hτ v
  rw [map_mul, toVel_neg_of_real hτ hP ℓ v, UnitAddTorus.mFourier_neg]

/-- **V38, the realness half.** A real packet's profile is real-valued. -/
theorem im_lift_eq_zero {P : Packet d τ} (hτ : 0 < τ) (hP : P.Real)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (P.lift hτ x v).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_lift hτ hP x v)

/-- **V38, the realness half — `MainData`'s `hureal`, pointwise.**

The `MainData` field is an a.e. statement; this is the pointwise one, which is strictly stronger
and is what `ae_im_boxLift_eq_zero` wraps.

⚠️ This is the item slice S7 could not land when it was first written: the velocity-side
conjugation law was absent from both repositories and from Mathlib, and is the register entry
`MATH-P08-witness-conj-srcft`. `AnalysisBase`'s `srcFtCLM_conj` supplied it, and this is its first
consumer. What the entry still covers is the survival of `Packet.Real` under `Packet.velMul` and
under the transport — not this. -/
theorem im_boxLift_eq_zero {P : Packet d τ} (hτ : 0 < τ) (hP : P.Real) (y w : Geometry.X d) :
    (P.boxLift hτ y w).im = 0 :=
  im_lift_eq_zero hτ hP _ _

/-- **V38, the realness half — `MainData`'s `hureal` verbatim.** -/
theorem ae_im_boxLift_eq_zero {P : Packet d τ} (hτ : 0 < τ) (hP : P.Real) :
    ∀ᵐ p ∂(volume : Measure (Geometry.X d × Geometry.X d)),
      (Function.uncurry (P.boxLift hτ) p).im = 0 :=
  Filter.Eventually.of_forall fun p => im_boxLift_eq_zero hτ hP p.1 p.2

/-! ## V40 — the `DtBridgeRegular` bundle at a packet -/

/-- **V40.** The descent to the torus of the `j`-th position derivative of the packet's lift.

This is `MainData`'s `Dzw γ` / `DzB γ`. -/
def dzFam (j : Fin d) : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x v => ∑ ℓ ∈ P.S, Complex.I * ((ℓ j : ℝ) : ℂ)
    * (UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v)

/-- **V40 — the largest item of slice S7.** `ass:P08-S` reified: the packet's lift satisfies the
whole `DtBridgeRegular` bundle, with the Schwartz fibre family `k ↦ (Φ_k)^∨`.

This is the finite-sum version of `Nonlinear.dtBridgeRegular_of_mFourier_mul_schwartz`, which does
the single mode. Both bounds are **uniform in the component, the position and the velocity**
(`∃ C, ∀ j x v`, never `∀ v, ∃ C`), which is possible because each fibre is Schwartz — hence
bounded, with the bound its own zeroth Schwartz seminorm — and the mode sum is finite.

Discharges `MainData`'s `hbridgeB`; with `Packet.lift_velMul`, also `hbridgew`. -/
theorem dtBridgeRegular_lift :
    DtBridgeRegular d (P.lift hτ) (P.dzFam hτ) (fun k => (P.Φ k).toVel hτ) := by
  classical
  -- the position slice of the lift, and of its descended position derivative, are continuous
  have hcont : ∀ v : EuclideanSpace ℝ (Fin d),
      Continuous fun x : UnitAddTorus (Fin d) => P.lift hτ x v := fun v =>
    continuous_finset_sum _ fun ℓ _ => (UnitAddTorus.mFourier ℓ).continuous.mul continuous_const
  have hcontDz : ∀ (j : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      Continuous fun x : UnitAddTorus (Fin d) => P.dzFam hτ j x v := fun j v =>
    continuous_finset_sum _ fun ℓ _ =>
      ((UnitAddTorus.mFourier ℓ).continuous.mul continuous_const).const_mul _
  -- one constant dominates every position derivative
  set Cz : ℝ := ∑ ℓ ∈ P.S, (∑ i : Fin d, |(ℓ i : ℝ)|)
    * SchwartzMap.seminorm ℝ 0 0 ((P.Φ ℓ).toVel hτ) with hCzdef
  -- one constant dominates every velocity derivative
  set Cv : ℝ := ∑ ℓ ∈ P.S, ∑ i : Fin d, SchwartzMap.seminorm ℝ 0 0
    (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} ((P.Φ ℓ).toVel hτ))
    with hCvdef
  refine
    { slice_meas := fun v => (hcont v).aestronglyMeasurable
      slice_int := fun v => CylinderFourier.integrable_of_bound_torusMeasure
        (hcont v).aestronglyMeasurable (∑ ℓ ∈ P.S, ‖(P.Φ ℓ).toVel hτ v‖) fun x => ?_
      pos_diff := fun v y => ?_
      pos_descend := fun j v y => (P.coordDerivX_lift hτ j y v).symm
      pos_deriv_meas := fun j v => (hcontDz j v).aestronglyMeasurable
      pos_bound := ⟨Cz, fun j v y => ?_⟩
      vel_diff := fun x v => ?_
      vel_deriv_meas := fun j v => ?_
      vel_bound := ⟨Cv, fun j x v => ?_⟩
      fibre_schwartz := fun k v => ?_ }
  · calc ‖P.lift hτ x v‖ ≤ ∑ ℓ ∈ P.S, ‖UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v‖ :=
          norm_sum_le _ _
      _ = ∑ ℓ ∈ P.S, ‖(P.Φ ℓ).toVel hτ v‖ :=
          Finset.sum_congr rfl fun ℓ _ => by
            rw [norm_mul, CylinderFourier.norm_mFourier_apply, one_mul]
  · exact DifferentiableAt.fun_sum fun ℓ _ =>
      (hasFDerivAt_mFourier_boxToTorus_mul ℓ ((P.Φ ℓ).toVel hτ v) y).differentiableAt
  · rw [P.coordDerivX_lift hτ j y v, hCzdef]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ℓ _ => ?_)
    have hterm : ‖Complex.I * ((ℓ j : ℝ) : ℂ)
        * (UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y) * (P.Φ ℓ).toVel hτ v)‖
        = |(ℓ j : ℝ)| * ‖(P.Φ ℓ).toVel hτ v‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, CylinderFourier.norm_mFourier_apply, one_mul]
    rw [hterm]
    refine mul_le_mul ?_ (SchwartzMap.norm_le_seminorm ℝ _ v) (norm_nonneg _)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)
    exact Finset.single_le_sum (f := fun i : Fin d => |(ℓ i : ℝ)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  · exact DifferentiableAt.fun_sum fun ℓ _ =>
      ((P.Φ ℓ).toVel hτ).differentiableAt.const_mul _
  · have hrw : (fun x : UnitAddTorus (Fin d) =>
        CoordSobolev.euclidCoordDerivX j (fun v' => P.lift hτ x v') v)
        = fun x : UnitAddTorus (Fin d) => ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x
          * CoordSobolev.euclidCoordDerivX j (fun v' => (P.Φ ℓ).toVel hτ v') v :=
      funext fun x => P.euclidCoordDerivX_lift hτ j x v
    rw [hrw]
    exact (continuous_finset_sum _ fun ℓ _ =>
      (UnitAddTorus.mFourier ℓ).continuous.mul continuous_const).aestronglyMeasurable
  · rw [P.euclidCoordDerivX_lift hτ j x v, hCvdef]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ℓ _ => ?_)
    rw [norm_mul, CylinderFourier.norm_mFourier_apply, one_mul,
      CylinderFourier.euclidCoordDerivX_schwartz j ((P.Φ ℓ).toVel hτ)]
    refine le_trans (SchwartzMap.norm_le_seminorm ℝ _ v) ?_
    exact Finset.single_le_sum (f := fun i : Fin d => SchwartzMap.seminorm ℝ 0 0
      (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} ((P.Φ ℓ).toVel hτ)))
      (fun i _ => apply_nonneg _ _) (Finset.mem_univ j)
  · rw [show (fun x : UnitAddTorus (Fin d) => P.lift hτ x v)
        = fun x => ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v from rfl,
      mFourierCoeff_finset_sum_mFourier_mul]
    by_cases hk : k ∈ P.S
    · rw [if_pos hk]
    · rw [if_neg hk, toVel_eq_zero hτ P hk, SchwartzMap.zero_apply]

/-- **V40, the `v^γ` form.** `MainData`'s `hbridgew` states the bundle at the *velocity-weighted*
lift `v^γ · G`, which is the lift of the monomial-image packet (`Packet.lift_velMul`). -/
theorem dtBridgeRegular_velMul_lift (γ : Fin d → ℕ) :
    DtBridgeRegular d (fun x v => velocityMonomial γ v * P.lift hτ x v)
      ((P.velMul γ).dzFam hτ) (fun k => ((P.velMul γ).Φ k).toVel hτ) := by
  have h := (P.velMul γ).dtBridgeRegular_lift hτ
  rwa [P.lift_velMul hτ γ] at h

end Packet

end

end LandauDamping.Nonlinear.Witness
