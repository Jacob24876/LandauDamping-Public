import Mathlib
import LandauDamping.Base.CylinderEnvelope
import LandauDamping.Gevrey.Nonlinear.DtBridge

/-!
# `𝒟ₜ` of a profile is an `L²` class, and `IsDtCoeff` is inhabited at nonzero data

`Gevrey/Nonlinear/DtBridge.lean` proves `def:P08-field`'s multiplier identity — `IsDtCoeff t h Dth`
— from a differential operator, but it deliberately leaves the `L²` obligation with the caller: it
takes `Dth j : CylinderL2 d d` as given and only asks for an a.e. identification. Nothing in the
tree discharged that obligation, so `IsDtCoeff` had no term at nonzero data. This module
discharges it.

## The route, and the route that was rejected

The synthesis here is direct: a representative of `𝒟ₜ` dominated by **one** `L¹∩L²` function of the
velocity alone is in `L²(cylinderMeasure d d)`, because the position factor is a probability measure
(`CylinderFourier.memLp_two_of_velocity_envelope`). `MemLp.toLp` then produces the class, and
`isDtCoeff_of_shiftedVelocityDeriv` is reused **verbatim**.

The multiplier route — `exists_unique_realizes_of_tsum_lintegral_lt_top` at `dtSymbol` — was costed
and **rejected** at the human gate, and the reason is worth keeping. Its hypothesis is cheap
(`memLp_formalCoeff_of_weighted` converts a bracket domination in one line) but its conclusion is an
`L²` class related to `h` only **a.e. at `srcCoeff`**, while `IsDtCoeff` is **pointwise at
`srcCoeffIntegral`** — pointwise on purpose, because `PacketCFourier.prod_deriv` evaluates it at
the shifted frequency `η − t·ℓ`, a null set. Identifying such a class with a differential
operator's image would require that image to already be an `L²` class, which is precisely the
obligation; `realize_unique` compares two `CylinderL2` elements and "the honest derivative is one of
them" is not a lemma. So no `Realizes`, no `multiplierApply` and no dilation appears below.

## The `MemLp` is in conclusion position, and the bound never stands alone

`memLp_dtField` concludes a **conjunction**: the membership and the norm comparison. The comparison
alone is satisfiable with both sides `⊤`, and `eLpNorm Φ 2 volume = ⊤` would make the `toReal` bound
of `exists_isDtCoeff_of_dtEnvelope` read `‖Dth j‖ ≤ 0`. `DtEnvelope.memLp_two` is what forbids that,
and the `ℝ≥0∞` clause of `memLp_dtField` is the junk-free primitive downstream code should consume.

## Nonvacuity, at a mode that exercises the position leg

`dtEnvelope_of_mFourier_mul_schwartz` exhibits the bundle at the separable profile
`e_ℓ(x)·χ(v)` at an **arbitrary** lattice mode `ℓ` — the same instance
`dtBridgeRegular_of_mFourier_mul_schwartz` is stated at, and for the same reason: at `ℓ = 0` the
position leg of `dtField` is identically zero and the `i k_j` half of the bridge would be exercised
by nothing. `exists_isDtCoeff_of_mFourier_mul_schwartz` then exhibits an `IsDtCoeff` at every `t`,
every `d`, every mode and every Schwartz profile, and `norm_isDtCoeff_witness` computes the
profile's norm as `‖χ‖_{L²}`, so "at nonzero data" is literal rather than moral.

## What this does *not* do

It does **not** derive `DtBridgeRegular` or `DtEnvelope` for `S_ε f_ε`. Propagating `ass:P08-S`'s
"smooth in `z`, Schwartz in `v`" through the Gaussian regularizer *at the level of a
representative* is formalized nowhere — `SepsWitness.lean` produces only an abstract `L²` class — so
a consumer at the packet's own profile must carry the bundle as a hypothesis. That is faithful to
`ass:P08-S`, which assumes exactly that `𝒟ₜ S_ε f_ε` is Schwartz in `v`, but it is a real residue
and it is filed as `MATH-P08-Seps-dtbundle`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `def:P08-field`, `ass:P08-S`.
-/

open MeasureTheory CylinderFourier CoordSobolev SchwartzMap LineDeriv Geometry
open scoped SchwartzMap ENNReal CylinderFourier

namespace LandauDamping.Nonlinear

noncomputable section

variable {d : ℕ}

/-! ## The field `𝒟ₜ = ∇_v − t∇_z`, read on the torus -/

/-- **`def:P08-field`'s operator, in the two legs `DtBridgeRegular` already supplies.**
`𝒟ₜ G = ∇_v G − t ∇_z G`, with the position leg presented as the descent `Dz` rather than
differentiated again: that is the shape `DtBridgeRegular.pos_descend` pins, and it is what makes
`dtField_boxToTorus` a two-rewrite proof rather than a second differentiation argument. -/
def dtField (t : ℝ) (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (j : Fin d) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v - (t : ℂ) * Dz j x v

/-- **`dtField` *is* the honest operator, on the box.** It agrees with
`CoordSobolev.shiftedVelocityDeriv t (dtLift G)` at every lift point and every velocity, so the
`MemLp` proved below is about `𝒟ₜ` itself and not about a proxy.

**This is the `hDt` hypothesis of `isDtCoeff_of_shiftedVelocityDeriv`, discharged once**, so no
caller writes it again.

Regime: every `t` (no sign condition), every component, every point of `Geometry.X d` and every
velocity; the only hypothesis is the bundle. -/
theorem dtField_boxToTorus (t : ℝ)
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hreg : DtBridgeRegular d G Dz b) (j : Fin d)
    (y : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)) :
    dtField t G Dz j (Internal.TorusBox.boxToTorus y) v
      = CoordSobolev.shiftedVelocityDeriv t (dtLift G) y
          ((CoordSobolev.toEuclid d).symm v) j := by
  rw [dtField, shiftedVelocityDeriv_dtLift t G j y v, hreg.pos_descend j v y]

/-! ## The envelope bundle -/

/-- **`ass:P08-S`'s `L²`-synthesis half, in the exact shape items below spend.**

`Φ` is **one** envelope for all three quantifiers: it is bound before the component `j`, before the
position `x` and before the velocity `v` (`∃ Φ, ∀ j x v`, never `∀ v, ∃ Φ`), so uniform-by-type
holds at the use site as well as at the statement site.

**Why this is a genuine addition and not a restatement of `DtBridgeRegular`.** That bundle's
`vel_bound`/`pos_bound` are *sup* bounds, and `volume` on `EuclideanSpace ℝ (Fin d)` is infinite for
`d ≥ 1`, so `L^∞ ⊄ L²`: a decaying envelope is strictly more information. Joint measurability is a
second genuine addition — `DtBridgeRegular` carries only slicewise measurability on the torus. -/
structure DtEnvelope (d : ℕ) (t : ℝ)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- `𝒟ₜ` of the representative is **jointly** measurable on the cylinder, componentwise. -/
  meas : ∀ j : Fin d, AEStronglyMeasurable
    (fun p : Cylinder d d => dtField t G Dz j p.1 p.2) (cylinderMeasure d d)
  /-- The envelope is square integrable — this is what puts `𝒟ₜ G` in `L²`. -/
  memLp_two : MemLp Φ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- The envelope is integrable — this is what makes the slice coefficients `L¹` in the velocity
  with a mode-uniform bound. -/
  integrable : Integrable Φ (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- One envelope dominates `𝒟ₜ G` — bound **before** the component, the position and the
  velocity. -/
  bound : ∀ (j : Fin d) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
    ‖dtField t G Dz j x v‖ ≤ Φ v

/-! ## The `L²` synthesis -/

/-- **The deliverable: `𝒟ₜ` of the representative is in `L²(cylinderMeasure d d)`.**

This is the literal condition of the deferral `MATH-P08-Dth-memLp` — a `MemLp _ 2
(cylinderMeasure d d)` for a shifted velocity derivative — and `dtField_boxToTorus` is what makes
the object the honest `CoordSobolev.shiftedVelocityDeriv` rather than a proxy.

The norm bound is stated in `ℝ≥0∞` beside the membership; it is the primitive downstream code
should consume, the `toReal` form below existing only for readability.

Regime: every `t`, every `d`, every component; the only hypothesis is the envelope bundle. -/
theorem memLp_dtField (t : ℝ)
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (henv : DtEnvelope d t G Dz Φ) (j : Fin d) :
    MemLp (fun p : Cylinder d d => dtField t G Dz j p.1 p.2) 2 (cylinderMeasure d d)
      ∧ eLpNorm (fun p : Cylinder d d => dtField t G Dz j p.1 p.2) 2 (cylinderMeasure d d)
          ≤ eLpNorm Φ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  CylinderFourier.memLp_two_of_velocity_envelope (henv.meas j) henv.memLp_two
    (fun p => henv.bound j p.1 p.2)

/-- **`ass:P08-S`'s three consequences, derived rather than assumed**, for a class presented by a
representative with an `L¹` velocity envelope.

`coeff_l1_bounded`'s `M` is `∫ Φ`, and it is **uniform in the mode by construction** — `Φ` does not
depend on the mode, which is exactly what the `∃ M, ∀ m` shape demands.

`slice_integrable` is a.e. in `v`, which is all that is derivable for an `Lp`-constructed class and
all the consumers spend; see `ProfileSliceRegular`'s own field docstring. Its proof does not use the
envelope at all — `L²` on the cylinder already gives `L¹` slices on the probability torus for a.e.
velocity.

Regime: every `t`, every `d`, every component. -/
theorem profileSliceRegular_dtField (t : ℝ)
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (henv : DtEnvelope d t G Dz Φ)
    (Dth : Fin d → CylinderL2 d d)
    (hDh : ∀ j, (Dth j : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => dtField t G Dz j p.1 p.2)
    (j : Fin d) :
    ProfileSliceRegular d (Dth j) := by
  have hb : ∀ᵐ p ∂(cylinderMeasure d d),
      ‖(Dth j : Cylinder d d → ℂ) p‖ ≤ Φ p.2 := by
    filter_upwards [hDh j] with p hp
    rw [hp]
    exact henv.bound j p.1 p.2
  have hcoeff := fun m : Fin d → ℤ =>
    CylinderFourier.integrable_mFourierCoeff_torusSlice_of_envelope
      (F := Dth j) (Φ := Φ) henv.integrable hb m
  exact
    { slice_integrable := by
        filter_upwards [CylinderFourier.ae_memLp_torusSlice (Dth j)] with v hv
        exact hv.integrable one_le_two
      coeff_integrable := fun m => (hcoeff m).1
      coeff_l1_bounded := ⟨∫ v : EuclideanSpace ℝ (Fin d), Φ v, fun m => (hcoeff m).2⟩ }

/-- **`def:P08-field`, with the multiplier's image exhibited rather than assumed.**

From a `DtBridgeRegular` bundle and an `L¹∩L²` velocity envelope on `𝒟ₜ` of the same
representative, there **exists** a family `Dth : Fin d → CylinderL2 d d` which is the `𝒟ₜ`-image of
`h` on the coefficient side, is identified a.e. with `dtField`, satisfies `ProfileSliceRegular`
componentwise, and is bounded in norm by the envelope's `L²` norm.

**The `toReal` in the last clause is honest only through `henv.memLp_two`**, which makes
`eLpNorm Φ 2 volume ≠ ⊤`. A caller wanting a junk-free bound should use `memLp_dtField`'s
`ℝ≥0∞` clause; this one exists for readability.

Regime: every `t` (no sign condition), every `d`; `h` supplied by the caller with its a.e.
identification. -/
theorem exists_isDtCoeff_of_dtEnvelope (t : ℝ) (h : CylinderL2 d d)
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : DtBridgeRegular d G Dz b) (henv : DtEnvelope d t G Dz Φ)
    (hh : (h : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => G p.1 p.2) :
    ∃ Dth : Fin d → CylinderL2 d d,
      IsDtCoeff t h Dth
        ∧ (∀ j, (Dth j : Cylinder d d → ℂ)
            =ᵐ[cylinderMeasure d d] fun p => dtField t G Dz j p.1 p.2)
        ∧ (∀ j, ProfileSliceRegular d (Dth j))
        ∧ ∀ j, ‖Dth j‖
            ≤ (eLpNorm Φ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
  classical
  refine ⟨fun j => (memLp_dtField t henv j).1.toLp _, ?_, ?_, ?_, ?_⟩
  · exact isDtCoeff_of_shiftedVelocityDeriv t h
      (fun j => (memLp_dtField t henv j).1.toLp _) G Dz b (dtField t G Dz) hreg hh
      (fun j y v => dtField_boxToTorus t hreg j y v)
      (fun j => MemLp.coeFn_toLp (memLp_dtField t henv j).1)
  · exact fun j => MemLp.coeFn_toLp (memLp_dtField t henv j).1
  · exact fun j => profileSliceRegular_dtField t henv
      (fun j => (memLp_dtField t henv j).1.toLp _)
      (fun j => MemLp.coeFn_toLp (memLp_dtField t henv j).1) j
  · intro j
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono henv.memLp_two.2.ne (memLp_dtField t henv j).2

/-- The profile itself is in `L²` from an `L²` velocity envelope. Needed only so that a witness can
produce an `h` at all; `exists_isDtCoeff_of_dtEnvelope` takes `h` from the caller.

Regime: every `d`; the bound at **every** `(x, v)`, `Ψ` bound before both. -/
theorem memLp_profile_of_dtEnvelope
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : AEStronglyMeasurable (fun p : Cylinder d d => G p.1 p.2) (cylinderMeasure d d))
    (hΨ : MemLp Ψ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hb : ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)), ‖G x v‖ ≤ Ψ v) :
    MemLp (fun p : Cylinder d d => G p.1 p.2) 2 (cylinderMeasure d d) :=
  (CylinderFourier.memLp_two_of_velocity_envelope hm hΨ (fun p => hb p.1 p.2)).1

/-! ## The satisfiability witness, at an arbitrary lattice mode -/

/-- The explicit envelope for the separable witness `e_ℓ(x)·χ(v)`: the velocity derivatives of `χ`
summed over the components, plus `|t|·(∑_i |ℓ_i|)·‖χ‖` for the position leg. Both summands are
`Φ`-shaped — functions of the velocity alone, uniform in the component and in the position. -/
def schwartzEnvelope (t : ℝ) (ℓ : Fin d → ℤ) (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun v => (∑ i : Fin d, ‖CoordSobolev.euclidCoordDerivX i (fun v' => χ v') v‖)
    + |t| * (∑ i : Fin d, |(ℓ i : ℝ)|) * ‖χ v‖

/-- The separable envelope is in `L¹ ∩ L²`, which is what `DtEnvelope` asks of it. Each summand is
the norm of a Schwartz function (`euclidCoordDerivX_schwartz`), and `volume` on
`EuclideanSpace ℝ (Fin d)` has temperate growth, so `SchwartzMap.memLp` applies at every exponent.

Regime: every `t`, every mode, every Schwartz `χ`. -/
theorem memLp_two_and_integrable_schwartzEnvelope (t : ℝ) (ℓ : Fin d → ℤ)
    (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (schwartzEnvelope t ℓ χ) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ∧ Integrable (schwartzEnvelope t ℓ χ) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hgen : ∀ p : ℝ≥0∞,
      MemLp (schwartzEnvelope t ℓ χ) p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro p
    have hderiv : ∀ i : Fin d,
        MemLp (fun v : EuclideanSpace ℝ (Fin d) =>
          ‖CoordSobolev.euclidCoordDerivX i (fun v' => χ v') v‖) p
          (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      intro i
      rw [CylinderFourier.euclidCoordDerivX_schwartz i χ]
      exact (SchwartzMap.memLp
        (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} χ) p
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).norm
    have hfe : (fun v : EuclideanSpace ℝ (Fin d) =>
          ∑ i : Fin d, ‖CoordSobolev.euclidCoordDerivX i (fun v' => χ v') v‖)
        = ∑ i : Fin d, fun v : EuclideanSpace ℝ (Fin d) =>
          ‖CoordSobolev.euclidCoordDerivX i (fun v' => χ v') v‖ := by
      funext v
      simp only [Finset.sum_apply]
    have hsum : MemLp (fun v : EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin d, ‖CoordSobolev.euclidCoordDerivX i (fun v' => χ v') v‖) p
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [hfe]
      exact memLp_finset_sum' Finset.univ fun i _ => hderiv i
    have hχ : MemLp (fun v : EuclideanSpace ℝ (Fin d) => ‖(χ v : ℂ)‖) p
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (SchwartzMap.memLp χ p (volume : Measure (EuclideanSpace ℝ (Fin d)))).norm
    exact hsum.add (hχ.const_mul (|t| * ∑ i : Fin d, |(ℓ i : ℝ)|))
  exact ⟨hgen 2, memLp_one_iff_integrable.mp (hgen 1)⟩

/-- **`DtEnvelope` is satisfiable, at the same separable profile and the same arbitrary lattice
mode `dtBridgeRegular_of_mFourier_mul_schwartz` is stated at.**

The mode is general and not `0` for the reason that witness's docstring records: at `ℓ = 0` the
position leg of `dtField` is identically zero, so the `i k_j` half of the bridge would be exercised
by nothing in the tree. Here `Dz j = i ℓ_j · e_ℓ ⊗ χ` is a genuinely nonzero object.

Regime: every `t`, every `d`, every mode `ℓ`, every Schwartz `χ`. -/
theorem dtEnvelope_of_mFourier_mul_schwartz (t : ℝ) (ℓ : Fin d → ℤ)
    (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    DtEnvelope d t (fun x v => UnitAddTorus.mFourier ℓ x * χ v)
      (fun j x v => Complex.I * ((ℓ j : ℝ) : ℂ) * (UnitAddTorus.mFourier ℓ x * χ v))
      (schwartzEnvelope t ℓ χ) := by
  -- the velocity leg, with the mode pulled out
  have hleg : ∀ (j : Fin d) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      dtField t (fun x' v' => UnitAddTorus.mFourier ℓ x' * χ v')
          (fun j' x' v' => Complex.I * ((ℓ j' : ℝ) : ℂ)
            * (UnitAddTorus.mFourier ℓ x' * χ v')) j x v
        = UnitAddTorus.mFourier ℓ x
            * (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} χ) v
          - (t : ℂ) * (Complex.I * ((ℓ j : ℝ) : ℂ)
              * (UnitAddTorus.mFourier ℓ x * χ v)) := by
    intro j x v
    rw [dtField, CoordSobolev.euclidCoordDerivX_const_mul j
      (UnitAddTorus.mFourier ℓ x) v χ.differentiableAt,
      CylinderFourier.euclidCoordDerivX_schwartz j χ]
  have hmodeC : Continuous fun p : Cylinder d d => UnitAddTorus.mFourier ℓ p.1 :=
    (UnitAddTorus.mFourier ℓ).continuous.comp continuous_fst
  have henvLp := memLp_two_and_integrable_schwartzEnvelope t ℓ χ
  refine
    { meas := fun j => ?_
      memLp_two := henvLp.1
      integrable := henvLp.2
      bound := fun j x v => ?_ }
  · have hfun : (fun p : Cylinder d d =>
        dtField t (fun x' v' => UnitAddTorus.mFourier ℓ x' * χ v')
          (fun j' x' v' => Complex.I * ((ℓ j' : ℝ) : ℂ)
            * (UnitAddTorus.mFourier ℓ x' * χ v')) j p.1 p.2)
        = fun p : Cylinder d d =>
          UnitAddTorus.mFourier ℓ p.1
              * (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} χ) p.2
            - (t : ℂ) * (Complex.I * ((ℓ j : ℝ) : ℂ)
                * (UnitAddTorus.mFourier ℓ p.1 * χ p.2)) :=
      funext fun p => hleg j p.1 p.2
    rw [hfun]
    refine Continuous.aestronglyMeasurable ?_
    exact ((hmodeC.mul
        ((∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} χ).continuous.comp
          continuous_snd)).sub
      (((hmodeC.mul (χ.continuous.comp continuous_snd)).const_mul
        (Complex.I * ((ℓ j : ℝ) : ℂ))).const_mul (t : ℂ)))
  · -- the two legs, each dominated by its own summand of `schwartzEnvelope`
    have hvel : ‖UnitAddTorus.mFourier ℓ x
          * (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} χ) v‖
        ≤ ∑ i : Fin d, ‖CoordSobolev.euclidCoordDerivX i (fun v' => χ v') v‖ := by
      have hn : ‖UnitAddTorus.mFourier ℓ x
            * (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} χ) v‖
          = ‖CoordSobolev.euclidCoordDerivX j (fun v' => χ v') v‖ := by
        rw [norm_mul, CylinderFourier.norm_mFourier_apply, one_mul,
          CylinderFourier.euclidCoordDerivX_schwartz j χ]
      rw [hn]
      exact Finset.single_le_sum
        (f := fun i : Fin d => ‖CoordSobolev.euclidCoordDerivX i (fun v' => χ v') v‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    have hpos : ‖(t : ℂ) * (Complex.I * ((ℓ j : ℝ) : ℂ)
          * (UnitAddTorus.mFourier ℓ x * χ v))‖
        ≤ |t| * (∑ i : Fin d, |(ℓ i : ℝ)|) * ‖(χ v : ℂ)‖ := by
      have hn : ‖(t : ℂ) * (Complex.I * ((ℓ j : ℝ) : ℂ)
            * (UnitAddTorus.mFourier ℓ x * χ v))‖
          = |t| * |(ℓ j : ℝ)| * ‖(χ v : ℂ)‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          CylinderFourier.norm_mFourier_apply]
        ring
      rw [hn]
      have hle : |(ℓ j : ℝ)| ≤ ∑ i : Fin d, |(ℓ i : ℝ)| :=
        Finset.single_le_sum (f := fun i : Fin d => |(ℓ i : ℝ)|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      have habs : (0 : ℝ) ≤ |t| := abs_nonneg t
      have hχ : (0 : ℝ) ≤ ‖(χ v : ℂ)‖ := norm_nonneg _
      gcongr
    rw [hleg j x v, schwartzEnvelope]
    exact le_trans (norm_sub_le _ _) (add_le_add hvel hpos)

/-- **`IsDtCoeff` is inhabited, at every `t`, every `d`, an arbitrary lattice mode and an arbitrary
Schwartz profile.**

This is the declaration `MATH-P08-Dth-memLp` asks for. Before it, `def:P08-field`'s multiplier
identity had no term at nonzero data: `isDtCoeff_of_shiftedVelocityDeriv` took `Dth` from the
caller and nothing constructed one.

It formalizes no source statement of its own beyond exhibiting one; `norm_isDtCoeff_witness` makes
"nonzero data" literal by computing `‖h‖ = ‖χ‖_{L²}`.

Regime: every `t` (no sign condition), every `d`, every mode, every Schwartz `χ`. -/
theorem exists_isDtCoeff_of_mFourier_mul_schwartz (t : ℝ) (ℓ : Fin d → ℤ)
    (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∃ (h : CylinderL2 d d) (Dth : Fin d → CylinderL2 d d),
      (h : Cylinder d d → ℂ)
          =ᵐ[cylinderMeasure d d] (fun p => UnitAddTorus.mFourier ℓ p.1 * χ p.2)
        ∧ IsDtCoeff t h Dth
        ∧ (∀ j, ProfileSliceRegular d (Dth j))
        ∧ ∀ j, ‖Dth j‖
            ≤ (eLpNorm (schwartzEnvelope t ℓ χ) 2
                (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
  have hcont : Continuous fun p : Cylinder d d => UnitAddTorus.mFourier ℓ p.1 * χ p.2 :=
    ((UnitAddTorus.mFourier ℓ).continuous.comp continuous_fst).mul
      (χ.continuous.comp continuous_snd)
  have hb : ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      ‖UnitAddTorus.mFourier ℓ x * χ v‖ ≤ ‖(χ v : ℂ)‖ := by
    intro x v
    rw [norm_mul, CylinderFourier.norm_mFourier_apply, one_mul]
  have hΨ : MemLp (fun v : EuclideanSpace ℝ (Fin d) => ‖(χ v : ℂ)‖) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (SchwartzMap.memLp χ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).norm
  have hmem : MemLp (fun p : Cylinder d d => UnitAddTorus.mFourier ℓ p.1 * χ p.2) 2
      (cylinderMeasure d d) :=
    memLp_profile_of_dtEnvelope hcont.aestronglyMeasurable hΨ hb
  obtain ⟨Dth, hdt, _hDh, hpsr, hnorm⟩ :=
    exists_isDtCoeff_of_dtEnvelope t (hmem.toLp _)
      (dtBridgeRegular_of_mFourier_mul_schwartz ℓ χ)
      (dtEnvelope_of_mFourier_mul_schwartz t ℓ χ) (MemLp.coeFn_toLp hmem)
  exact ⟨hmem.toLp _, Dth, MemLp.coeFn_toLp hmem, hdt, hpsr, hnorm⟩

/-- **The witness's data is nonzero, literally.** The profile `h` of
`exists_isDtCoeff_of_mFourier_mul_schwartz` has `‖h‖ = ‖χ‖_{L²(volume)}`: the mode `e_ℓ` has
modulus `1` and the position factor has mass `1`, so the whole `L²` norm is the velocity profile's.

Combined with `χ ≠ 0` this makes "an `IsDtCoeff` at nonzero data" a literal statement rather than a
moral one — the register entry it discharges is titled "No `IsDtCoeff` at nonzero data exists".

Regime: every `t` (the norm does not see `t`), every mode `ℓ`, every Schwartz `χ`, and any `h`
identified a.e. with the separable profile. -/
theorem norm_isDtCoeff_witness (ℓ : Fin d → ℤ) (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {h : CylinderL2 d d}
    (hh : (h : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => UnitAddTorus.mFourier ℓ p.1 * χ p.2) :
    ‖h‖ = (eLpNorm (fun v => χ v) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
  have hne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hn : ∀ p : Cylinder d d,
      ‖UnitAddTorus.mFourier ℓ p.1 * χ p.2‖ₑ = ‖(χ p.2 : ℂ)‖ₑ := by
    intro p
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_mul,
      CylinderFourier.norm_mFourier_apply, one_mul]
  rw [Lp.norm_def, eLpNorm_congr_ae hh]
  congr 1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne htop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hne htop]
  congr 1
  calc ∫⁻ p : Cylinder d d, ‖UnitAddTorus.mFourier ℓ p.1 * χ p.2‖ₑ ^ (2 : ℝ≥0∞).toReal
        ∂(cylinderMeasure d d)
      = ∫⁻ p : Cylinder d d, ‖(χ p.2 : ℂ)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(cylinderMeasure d d) :=
        lintegral_congr fun p => by rw [hn p]
    _ = ∫⁻ v, ‖(χ v : ℂ)‖ₑ ^ (2 : ℝ≥0∞).toReal
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        CylinderFourier.lintegral_cylinderMeasure_comp_snd
          (g := fun v => ‖(χ v : ℂ)‖ₑ ^ (2 : ℝ≥0∞).toReal)
          (χ.continuous.aestronglyMeasurable.enorm.pow_const _)

end

end LandauDamping.Nonlinear
