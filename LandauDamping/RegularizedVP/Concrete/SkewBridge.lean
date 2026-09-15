import LandauDamping.RegularizedVP.Concrete.Quadratic
import LandauDamping.RegularizedVP.Concrete.IBP
import LandauDamping.Gevrey.Nonlinear.Witness.Descent
import LandauDamping.Gevrey.Nonlinear.Witness.Lift
import LandauDamping.Gevrey.Nonlinear.Cancellation

/-!
# The skew bridge for the quadratic bundle

Register entry `MATH-P16-seps-smooth-lift`. This module builds a term of
`L2SkewBridgeData (2π) (quadraticBundle …) f t` — the per-time datum `mr4_L2_ceiling` needs — from
the analytic inputs that this packet genuinely cannot supply, and thereby closes the *second*
obstruction that entry records while leaving the first one open and named.

## The obstruction that is closed here

That entry's restatement found that `L2SkewBridgeData` is **unsatisfiable** for any bundle whose
`physRep` is not an isometric identification, and that the reason is a genuine non-commutation
rather than a missing lemma: writing `m(D)⁻¹ := physRep`, the field `hf_rep` pins the lift to
`S_ε m(D)⁻¹ (f t)` while `hL2_eq`'s left-hand side is `m(D)⁻¹ S_ε (𝓕 · 𝒟ₜ S_ε (f t))`, and
`m(D)⁻¹` commutes with `S_ε` and with `𝒟ₜ` but not with multiplication by the field `𝓕`. Routing
the freedom through `descend` moves the same obstruction into `htransport`.

Gate `G3` has since been reverted to branch **(P-A)**: `physRep = physicalOf` is the plain
inclusion `A₀ : L²(P_M·μ) ↪ L²(μ)` (`DEC-7`, reopened). At budget `M = 0` that inclusion is
norm-preserving and coincides with `xastZeroIso` (`norm_physicalOf_zero`,
`physicalOf_zero_eq_xastZeroIso`), so the only fact `hL2_eq` needs about it is the intertwining
`A₀ ∘ S_ε = S_ε^{phys} ∘ A₀` (`physicalOf_zero_SepsXast`) — an identity, not an approximation. The
triple `hf_rep` / `hL2_eq` / `htransport` is therefore coherent, and `skewBridge_of_lift` below
constructs it.

## What is derived, and what is assumed

`QuadraticSkewLift` carries the inputs; `skewBridge_of_lift` derives six of the structure's twelve
fields from them:

* `hu_per` — from the box lift, by `zPeriodicLift_of_isBoxLift`: periodicity is a property of the
  cover `boxToTorus` and of nothing else.
* `hF_smooth` and `hdivfree` — from `hE_field`, which pins the real field to (minus) the bundle's
  own `Feps`: smoothness descends from `PhaseSupW.smooth`, and the shifted divergence of a
  free-transport pullback of a real `C¹` field vanishes identically
  (`Nonlinear.shiftedDivergence_realTransport_eq_zero`, `lem:P08-annih`).
* `hIBP` — from `shiftedDivIBP_of_integrable`, i.e. the gate is a theorem given smoothness,
  periodicity and the integrability package.
* `htransport` — from `Nonlinear.Witness.liftL2Transport_of_isBoxLift`, which needs only `0 < d`
  and the two box lifts.
* `hL2_eq` — from `hskew_rep` and the intertwining above. **This is the field that was
  unsatisfiable before the `G3` reversal.**

Assumed, and each one is exactly a clause of what stays open:

* `u`, `hu_smooth`, `hu_box`, `hf_rep` — *a smooth `2π`-periodic representative of `S_ε A₀ (f t)`
  descending onto it*. Nothing in either repository supplies one: `SepsXast`/`SepsPhysCLM` are
  bounded multipliers on `L²` and every statement about them is at the level of a.e. classes. This
  is the obstruction `MATH-P16-seps-smooth-lift` was **originally** filed for, and it is the one
  that stays open.
* `Efield`, `hE_field`, `hE_per` — *the field is real-valued*. `fieldCoeff_conjSymmetric`
  (`Gevrey/Nonlinear/Cancellation/Realness.lean`) is the coefficient-level conjugate symmetry, but
  no lemma carries it through `inverseFourierSeries` to realness of `field`; that is
  `MATH-P08-Wreal` together with `MATH-P08-conjsym-open`, both open and both named by the
  blueprint as live prerequisites of this layer. `hE_per` is separate only because
  `fourierMode_periodic` was deliberately **not ported** into
  `Base/FieldTrace/Field.lean` (its own docstring records the omission).
* `hskew_box`, `hskew_rep` — *the pointwise product of the lift's shifted derivative with the
  field descends onto the carrier product*. This is again a statement about `u`, so it is part of
  the same residual rather than a separate one.
* `hint`, `hdecay` — the integrability package of `ShiftedDivIBPIntegrable` and the `v`-boundary
  flux. `Concrete/IBP.lean` retired `VDecayFlux` as a *necessary* input for the `v`-half, but the
  structure still carries the field, so it is carried here.

## A sign, recorded rather than smoothed over

`L₂ = −S_ε(𝓕·𝒟ₜS_ε f)` carries a minus sign that `hL2_eq` does not, so the structure's `F` is
**minus** the bundle's field: `hE_field` says
`((transportField Efield t z v j : ℝ) : ℂ) = -(Feps … .toFun z v j)`. Nothing is lost — `hdivfree`
and `hIBP` are invariant under `F ↦ -F`, and `l2_skew_cancellation`'s conclusion is a vanishing
real part — but the reading "`F` is the field" is off by a sign in the landed interface, and that
is worth knowing before someone tries to instantiate `F := 𝓕`.
-/

open MeasureTheory Geometry
open CylinderFourier PeriodicBox FieldTrace

attribute [-instance] SetLike.GradeZero.instMonoid
attribute [-instance] SetLike.GradeZero.instCommMonoid
attribute [-instance] SetLike.GradeZero.instSemiring
attribute [-instance] SetLike.GradeZero.instCommSemiring
attribute [-instance] SetLike.GradeZero.instRing
attribute [-instance] SetLike.GradeZero.instCommRing
attribute [-instance] SetLike.GradeZero.instAlgebra

namespace RegularizedVP

open LandauDamping

/-! ## Two generic facts about box lifts -/

/-- **A box lift is automatically `2π`-periodic in the position block.**

`Nonlinear.Witness.zPeriodicLift_dtLift` proves this for the canonical lift `dtLift G` of an
arbitrary profile; a box lift *is* such a lift, by its own defining pointwise identity, so no
property of the lifted class is used. -/
theorem zPeriodicLift_of_isBoxLift {d : ℕ} {u : Geometry.X d → Geometry.X d → ℂ}
    {A : CylinderL2 d d} (h : Nonlinear.Witness.IsBoxLift u A) :
    ZPeriodicLift (2 * Real.pi) u := by
  obtain ⟨a, -, hu⟩ := h
  intro z v j
  have h1 := Nonlinear.Witness.zPeriodicLift_dtLift (d := d) (fun τ w => a (τ, w)) z v j
  simp only [Nonlinear.dtLift] at h1
  rw [hu, hu]
  exact h1

/-- The free-transport pullback of a real field on the position space: `F(z,v) = E(z + t·v)`.

This is the shape `hdivfree` is discharged in, and the shape `Nonlinear.witFdrift` uses for the
`P08` witness. -/
def transportField {d : ℕ} (E : Geometry.X d → (Fin d → ℝ)) (t : ℝ) :
    Geometry.X d → Geometry.X d → (Fin d → ℝ) :=
  fun z v j => E (z + t • v) j

@[simp] theorem transportField_apply {d : ℕ} (E : Geometry.X d → (Fin d → ℝ)) (t : ℝ)
    (z v : Geometry.X d) (j : Fin d) :
    transportField E t z v j = E (z + t • v) j := rfl

theorem transportField_zero_snd {d : ℕ} (E : Geometry.X d → (Fin d → ℝ)) (t : ℝ)
    (z : Geometry.X d) (j : Fin d) : transportField E t z 0 j = E z j := by
  rw [transportField_apply, smul_zero, add_zero]

/-- A real field recovered as the real part of a `PhaseSupW` field at a fixed velocity is `C^∞`.

Stated over an arbitrary `PhaseSupW` element so that the heavy `FepsTotal` term never enters the
elaboration of the smoothness argument. -/
theorem contDiff_of_re_slice {d N : ℕ} {E : Geometry.X d → (Fin d → ℝ)} (a : PhaseSupW d N)
    (h : ∀ (z : Geometry.X d) (j : Fin d), E z j = (-(a.toFun z 0 j)).re) :
    ContDiff ℝ (⊤ : ℕ∞) E := by
  have hpair : ContDiff ℝ (⊤ : ℕ∞) fun z : Geometry.X d => (z, (0 : Geometry.X d)) :=
    contDiff_id.prodMk contDiff_const
  have hslice : ContDiff ℝ (⊤ : ℕ∞) fun z : Geometry.X d => a.toFun z 0 := a.smooth.comp hpair
  have heq : E = fun z : Geometry.X d => fun j : Fin d => (-(a.toFun z 0 j)).re := by
    funext z j
    exact h z j
  rw [heq]
  refine contDiff_pi.mpr fun j => ?_
  have hj : ContDiff ℝ (⊤ : ℕ∞) fun z : Geometry.X d => a.toFun z 0 j := contDiff_pi.mp hslice j
  exact Complex.reCLM.contDiff.comp hj.neg

/-- `A₀` turns the negated transport term into the physical one: the equation `hL2_eq` needs, with
the sign of `L₂` and the two `map_neg`s spelled out so that no `rw` has to see through the
`Xast`/`Lp` instance forwarding. -/
theorem physicalOf_zero_neg_SepsXast (d : ℕ) (ε : ℝ) (x : Xast d 0) :
    physicalOf d 0 (-(SepsXast d ε x)) = SepsPhysCLM d ε (physicalOf d 0 (-x)) := by
  rw [map_neg (physicalOf d 0) (SepsXast d ε x), physicalOf_zero_SepsXast,
    map_neg (physicalOf d 0) x, map_neg (SepsPhysCLM d ε)]

/-! ## The inputs

One structure, holding exactly the analytic facts about the state `f t` that this packet does not
prove. See the module docstring for the clause-by-clause account of what each field is. -/

/-- **The analytic data the quadratic skew bridge needs and this packet does not supply**: a
smooth `2π`-periodic representative of the smoothed physical state, a real representative of the
field, and the descent of their product onto the carrier.

Everything here is a statement about `f t` alone -- the bundle's `gradVf0` and `v`-decay class do
not appear -- so the same datum serves every quadratic bundle over the same field data. -/
structure QuadraticSkewLift (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (f : ℝ → Xast d 0) (t : ℝ) where
  /-- A representative of `S_ε A₀ (f t)` on the `2π`-cover. -/
  u : Geometry.X d → Geometry.X d → ℂ
  /-- A real representative of the field, on the position space, before the transport pullback. -/
  Efield : Geometry.X d → (Fin d → ℝ)
  /-- `u` is `C^∞`. -/
  hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u)
  /-- `u` descends to the cylinder: it is a box lift of some `L²` class. -/
  hu_box : ∃ A : CylinderL2 d d, Nonlinear.Witness.IsBoxLift u A
  /-- The transported real field is **minus** the bundle's own field; see the module docstring on
  the sign. -/
  hE_field : ∀ (z v : Geometry.X d) (j : Fin d),
    ((transportField Efield t z v j : ℝ) : ℂ)
      = -((FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0) (f t) t).toFun z v j)
  /-- The real field is `2π`-periodic in each position coordinate. -/
  hE_per : ∀ (x : Geometry.X d) (j i : Fin d),
    Efield (x + Pi.single i (2 * Real.pi)) j = Efield x j
  /-- The skew integrand descends too. -/
  hskew_box : ∃ B : CylinderL2 d d,
    Nonlinear.Witness.IsBoxLift (skewIntegrand t (transportField Efield t) u) B
  /-- The integrability package the integration by parts consumes. -/
  hint : ShiftedDivIBPIntegrable (2 * Real.pi) t (transportField Efield t) u
  /-- The `v`-boundary flux vanishes. -/
  hdecay : VDecayFlux t (transportField Efield t) u
  /-- `u` really represents the smoothed physical state. -/
  hf_rep : Nonlinear.Witness.descend u = SepsPhysCLM d ε (physicalOf d 0 (f t))
  /-- The skew integrand really represents the carrier product `−𝓕·𝒟ₜS_ε(f t)`. -/
  hskew_rep : Nonlinear.Witness.descend (skewIntegrand t (transportField Efield t) u)
    = physicalOf d 0 (-(prodLowConcrete d 0 N
        (FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0) (f t) t)
        (DtSepsXast d ε hε t (f t))))

namespace QuadraticSkewLift

variable {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {W : LatticeVec d → ℂ} {C_W γW : ℝ} {hC_W : 0 < C_W}
  {hγW : 0 ≤ γW}
  {hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW))}
  {q : ℕ} {hq : d < 2 * q} {T : ℝ} {hT : (0 : ℝ) ≤ T} {f : ℝ → Xast d 0} {t : ℝ}

/-! ### The derived fields -/

/-- The real field, recovered pointwise as the real part of the bundle's field at `v = 0`. This is
the equation every smoothness statement about `Efield` goes through. -/
theorem Efield_eq (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t)
    (z : Geometry.X d) (j : Fin d) :
    b.Efield z j
      = (-((FepsTotal d 0 N hε W hC_W hγW hW q hq hT
            (physicalOf d 0) (f t) t).toFun z 0 j)).re := by
  have h := b.hE_field z 0 j
  rw [transportField_zero_snd] at h
  rw [← h, Complex.ofReal_re]

/-- `Efield` is `C^∞`, because the bundle's field is (`PhaseSupW.smooth`) and taking a real part
at a fixed velocity is a continuous linear operation. -/
theorem contDiff_Efield (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t) :
    ContDiff ℝ (⊤ : ℕ∞) b.Efield :=
  contDiff_of_re_slice _ (fun z j => b.Efield_eq z j)

/-- **`hF_smooth`**: the transported field is `C^∞` on the product. -/
theorem contDiff_transportField (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : Geometry.X d × Geometry.X d =>
      transportField b.Efield t p.1 p.2 := by
  have hmap : ContDiff ℝ (⊤ : ℕ∞) fun p : Geometry.X d × Geometry.X d => p.1 + t • p.2 :=
    contDiff_fst.add (contDiff_snd.const_smul t)
  exact b.contDiff_Efield.comp hmap

/-- **`hdivfree`**: the shifted divergence of a free-transport pullback of a real `C¹` field
vanishes identically -- `lem:P08-annih`, in the exact shape `l2_skew_cancellation` wants. -/
theorem shiftedDivergence_eq_zero (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t)
    (z v : Geometry.X d) :
    CoordSobolev.shiftedDivergence t
      (fun z' v' j => ((transportField b.Efield t z' v' j : ℝ) : ℂ)) z v = 0 :=
  Nonlinear.shiftedDivergence_realTransport_eq_zero
    (fun j => (contDiff_pi.mp b.contDiff_Efield j).differentiable (by simp)) t z v

/-- **`hu_per`**: `2π`-periodicity of the lift, from the cover alone. -/
theorem zPeriodicLift_u (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t) :
    ZPeriodicLift (2 * Real.pi) b.u := by
  obtain ⟨A, hA⟩ := b.hu_box
  exact zPeriodicLift_of_isBoxLift (A := A) hA

/-- The field's own periodicity, transported to the pullback -- `shiftedDivIBP_of_integrable`'s
`hFper`. -/
theorem transportField_periodic (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t)
    (z v : Geometry.X d) (j i : Fin d) :
    transportField b.Efield t (z + Pi.single i (2 * Real.pi)) v j
      = transportField b.Efield t z v j := by
  rw [transportField_apply, transportField_apply,
    show z + Pi.single i (2 * Real.pi) + t • v = z + t • v + Pi.single i (2 * Real.pi) by
      abel]
  exact b.hE_per (z + t • v) j i

/-- **`hIBP`**: the integration-by-parts gate is a theorem here, by `Concrete/IBP.lean`. -/
theorem shiftedDivIBP (hd : 0 < d) (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t) :
    ShiftedDivIBP (2 * Real.pi) t (transportField b.Efield t) b.u :=
  shiftedDivIBP_of_integrable hd Real.two_pi_pos b.contDiff_transportField b.hu_smooth
    (fun z v j i => b.transportField_periodic z v j i) b.zPeriodicLift_u b.hint

/-- **`htransport`**: two box lifts and `0 < d` are all `liftL2Transport_of_isBoxLift` needs. -/
theorem liftL2Transport (hd : 0 < d)
    (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t) :
    LiftL2Transport (2 * Real.pi) (Nonlinear.Witness.descend (d := d)) b.u
      (skewIntegrand t (transportField b.Efield t) b.u) := by
  obtain ⟨A, hA⟩ := b.hu_box
  obtain ⟨B, hB⟩ := b.hskew_box
  exact Nonlinear.Witness.liftL2Transport_of_isBoxLift hd hA hB

end QuadraticSkewLift

/-! ## The bridge

`hL2_eq` is where the reverted gate `G3` is spent: `A₀` intertwines `S_ε` with its physical avatar
exactly (`physicalOf_zero_SepsXast`), so the carrier-side `L₂` and the lift-side skew integrand
agree without a commutator. -/

/-- **The skew-bridge datum for the quadratic bundle**, from the analytic inputs of
`QuadraticSkewLift`.

Six of the twelve fields are derived here (`hu_per`, `hF_smooth`, `hdivfree`, `hIBP`,
`htransport`, `hL2_eq`); the module docstring says which and why the others are not. `hL2_eq` is
the field that no bundle with a nontrivial-multiplier `physRep` can satisfy, and it is the reason
`DEC-7` was reverted to the plain inclusion. -/
noncomputable def skewBridge_of_lift (d N : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc)
    (f : ℝ → Xast d 0) (t : ℝ)
    (b : QuadraticSkewLift d N hε W hC_W hγW hW q hq hT f t) :
    L2SkewBridgeData (2 * Real.pi)
      (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc) f t where
  u := b.u
  F := transportField b.Efield t
  descend := Nonlinear.Witness.descend (d := d)
  hu_smooth := b.hu_smooth
  hu_per := b.zPeriodicLift_u
  hF_smooth := b.contDiff_transportField
  hdivfree := b.shiftedDivergence_eq_zero
  hdecay := b.hdecay
  hIBP := b.shiftedDivIBP hd
  htransport := b.liftL2Transport hd
  hf_rep := b.hf_rep
  hL2_eq := by
    change physicalOf d 0 (L2 (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0) t (f t))
      = SepsPhysCLM d ε (Nonlinear.Witness.descend
          (skewIntegrand t (transportField b.Efield t) b.u))
    rw [quadraticOperators_L2 d N hε W hC_W hγW hW q hq hT gradVf0 t (f t), b.hskew_rep]
    exact physicalOf_zero_neg_SepsXast d ε _

/-! ## The headline, with the bridge replaced by the lift

Same statement as `regularizedVP_quadratic_gwp`, with the twelve-field per-time structure replaced
by the analytic inputs -- which is a strictly weaker hypothesis and a much more concrete one. -/

/-- **The P00 headline for the quadratic regularized profile equation**, conditional on the smooth
lift rather than on the full skew bridge.

`regularizedVP_quadratic_gwp` composed with `skewBridge_of_lift`. Everything else in the chain is
unconditional; the residual hypothesis is exactly `MATH-P16-seps-smooth-lift`'s original content
(a smooth `2π`-periodic representative of `S_ε A₀ f(t)`) together with realness of the field
(`MATH-P08-Wreal`, `MATH-P08-conjsym-open`) and the integrability package. -/
theorem regularizedVP_quadratic_gwp_of_lift (d N : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : 0 < T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc) (f_in : Xast d 0)
    (hlift : ∀ (f : ℝ → Xast d 0) (Tmax : ℝ), f 0 = f_in →
      AbstractODE.IsMaximalSolution
        (quadraticBundle d N hε W hC_W hγW hW q hq hT.le hr hs gradVf0 vdc hvdc).NL T f Tmax →
      ∀ t ∈ Set.Ico (0 : ℝ) Tmax,
        QuadraticSkewLift d N hε W hC_W hγW hW q hq hT.le f t) :
    ∃ f : ℝ → Xast d 0,
      f 0 = f_in ∧
      AbstractODE.IsMaximalSolution
        (quadraticBundle d N hε W hC_W hγW hW q hq hT.le hr hs gradVf0 vdc hvdc).NL T f T ∧
      (∃ C ≥ 0, ∀ t ∈ Set.Ico (0 : ℝ) T,
        ‖f t‖ ≤ (‖f_in‖ + C) * Real.exp (C * (1 +
          ‖(quadraticBundle d N hε W hC_W hγW hW q hq hT.le hr hs
            gradVf0 vdc hvdc).physRep f_in‖))) ∧
      (∀ (g : ℝ → Xast d 0) (Tmax' : ℝ), g 0 = f_in →
        AbstractODE.IsMaximalSolution
          (quadraticBundle d N hε W hC_W hγW hW q hq hT.le hr hs gradVf0 vdc hvdc).NL T g Tmax' →
        Set.EqOn g f (Set.Ico (0 : ℝ) T)) :=
  regularizedVP_quadratic_gwp d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc f_in
    (fun f Tmax hf0 hmax t ht =>
      skewBridge_of_lift d N hd hε W hC_W hγW hW q hq hT.le hr hs gradVf0 vdc hvdc f t
        (hlift f Tmax hf0 hmax t ht))

end RegularizedVP
