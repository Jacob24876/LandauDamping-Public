import Mathlib
import LandauDamping.Base.CoordSobolev.LeibnizProduct
import LandauDamping.Gevrey.Nonlinear.Witness.Drift.Modes
import LandauDamping.Gevrey.Nonlinear.Cancellation

/-!
# P08 Stage C slice S10 — the drift layer: the `v`-flux gate and the integration by parts

The two remaining gated structures of `RegularizedVP.l2_skew_cancellation` are
`VDecayFlux` (the boundary flux at infinity in velocity) and `ShiftedDivIBP` (the
shifted-divergence integration by parts over one period box).  This module discharges both at the
witness's drift field `F(z,v) = E(z + t·v)` and the packet's lift, at **arbitrary `t`**.

## Why this is a product rule and not a divergence theorem

`𝒟ₜ = ∇_v − t∇_z` **annihilates every function of `z + t·v`**: that is the already-landed
`shiftedVelocityDeriv_realTransport_eq_zero`, and it says nothing about the field beyond
differentiability (`rem:P08-kinematics`).  Consequently the shear field slides *inside* the
derivative,

`E_j(z+tv) · 𝒟ₜ_j Φ = 𝒟ₜ_j (E_j(z+tv) · Φ)`,

which is `shiftedVelocityDeriv_pullback_mul` below — a product rule, one line of calculus once the
annihilation is in hand.  What remains is the integral of a *total* `𝒟ₜ`-derivative, and at packet
data that object is a **finite sum of mode ⊗ Schwartz terms**, each of which integrates to zero by
`Witness/Drift/Modes.lean`: the velocity leg by Schwartz decay through the Fourier transform at
frequency `0`, the position leg by mode orthogonality on the box.

No Gauss–Green on a half-infinite domain is priced anywhere, and no fundamental theorem of calculus
is used on either leg.

## `t` is free

Nothing below inspects the size of `t`.  The shear enters only as the chirp
`e^{i t ⟪ℓ, v⟫}` (`boxMode_transport`), a temperate multiplier, so the velocity factor of each term
stays Schwartz whatever `t` is; and it enters the position leg only as the scalar in front of
`i m_j`.  The statements are therefore at an arbitrary real `t` — gate **G-T(a)** — and the
fallback **G-T(c)** (carrying `hIBP` as a hypothesis) is not taken.

**No `alignment:` rows.** No labelled statement is formalized here; every blueprint item of this
slice carries `faithfulness: helper`.

## The dimension hypothesis

`shiftedDivIBP_packet` carries `0 < d`, inherited from `fundamentalDomain_ae_eq`: at `d = 0` the
`Pi`-order interval `Set.Ico 0 (fun _ => 2π)` is empty, so `RegularizedVP.fundamentalDomain 0 P` is
empty.  See `Witness/Descent.lean`'s module docstring.  `vDecayFlux_packet` needs no such
hypothesis.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier SchwartzMap LineDeriv

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ} {τ : ℝ}

/-! ## The product rule for `𝒟ₜ` -/

/-- The Leibniz rule for `𝒟ₜ = ∇_v − t∇_z`, componentwise.  It is the coordinate Leibniz rule on
each of the two legs, and the `−t` passes through.

The two legs are named as `have`s rather than rewritten in place, because
`CoordSobolev.coordDerivX_mul` is stated at a general normed *algebra* and at `𝔸 = ℂ` the
`NormedAddCommGroup ℂ` / `NormedSpace ℝ ℂ` instances it reaches through
`NormedRing`/`NormedAlgebra` are defeq to but not syntactically equal to the ones
`CoordSobolev.shiftedVelocityDeriv` carries here.  `rw` then reports *"did not find an occurrence
of the pattern"* on a goal that visibly contains it, while `exact` succeeds -- the measured hazard
AGENTS.md records for statements over a general normed space. -/
theorem shiftedVelocityDeriv_mul (t : ℝ) (f g : Geometry.X d → Geometry.X d → ℂ)
    (z v : Geometry.X d) (j : Fin d)
    (hfv : DifferentiableAt ℝ (fun w : Geometry.X d => f z w) v)
    (hfz : DifferentiableAt ℝ (fun y : Geometry.X d => f y v) z)
    (hgv : DifferentiableAt ℝ (fun w : Geometry.X d => g z w) v)
    (hgz : DifferentiableAt ℝ (fun y : Geometry.X d => g y v) z) :
    CoordSobolev.shiftedVelocityDeriv t (fun z' v' => f z' v' * g z' v') z v j
      = CoordSobolev.shiftedVelocityDeriv t f z v j * g z v
        + f z v * CoordSobolev.shiftedVelocityDeriv t g z v j := by
  simp only [CoordSobolev.shiftedVelocityDeriv]
  have hv : CoordSobolev.coordDerivX j (fun w : Geometry.X d => f z w * g z w) v
      = CoordSobolev.coordDerivX j (fun w : Geometry.X d => f z w) v * g z v
        + f z v * CoordSobolev.coordDerivX j (fun w : Geometry.X d => g z w) v :=
    CoordSobolev.coordDerivX_mul j v hfv hgv
  have hz : CoordSobolev.coordDerivX j (fun y : Geometry.X d => f y v * g y v) z
      = CoordSobolev.coordDerivX j (fun y : Geometry.X d => f y v) z * g z v
        + f z v * CoordSobolev.coordDerivX j (fun y : Geometry.X d => g y v) z :=
    CoordSobolev.coordDerivX_mul j z hfz hgz
  rw [hv, hz]
  ring

/-- `𝒟ₜ` is additive over a `Finset` sum of summands differentiable in each block separately. -/
theorem shiftedVelocityDeriv_finset_sum {ι : Type*} (t : ℝ) (s : Finset ι)
    (f : ι → Geometry.X d → Geometry.X d → ℂ) (z v : Geometry.X d) (j : Fin d)
    (hv : ∀ i ∈ s, DifferentiableAt ℝ (fun w : Geometry.X d => f i z w) v)
    (hz : ∀ i ∈ s, DifferentiableAt ℝ (fun y : Geometry.X d => f i y v) z) :
    CoordSobolev.shiftedVelocityDeriv t (fun z' v' => ∑ i ∈ s, f i z' v') z v j
      = ∑ i ∈ s, CoordSobolev.shiftedVelocityDeriv t (f i) z v j := by
  simp only [CoordSobolev.shiftedVelocityDeriv]
  rw [CoordSobolev.coordDerivX_finset_sum j s (fun i => fun w : Geometry.X d => f i z w) v hv,
    CoordSobolev.coordDerivX_finset_sum j s (fun i => fun y : Geometry.X d => f i y v) z hz,
    Finset.mul_sum,
    ← Finset.sum_sub_distrib]

/-- **V52 — the annihilation, in the form the integration by parts consumes.**

The free-transport pullback of any differentiable field slides **inside** `𝒟ₜ`, because `𝒟ₜ`
annihilates it (`shiftedVelocityDeriv_realTransport_eq_zero`, `lem:P08-annih`).  This is the item
that repeals the old gate G-D(c): what the drift integration by parts needs is a product rule, not
a divergence theorem on a half-infinite domain.

Regime: every `t` (no sign, no size condition), every componentwise differentiable real field `E`,
every `Φ` differentiable in each block separately, every `(z,v)` and every `j`. -/
theorem shiftedVelocityDeriv_pullback_mul (t : ℝ) {E : Geometry.X d → (Fin d → ℝ)}
    (hE : ∀ j : Fin d, Differentiable ℝ (fun x : Geometry.X d => E x j))
    {Φ : Geometry.X d → Geometry.X d → ℂ}
    (hΦv : ∀ z : Geometry.X d, Differentiable ℝ (fun w : Geometry.X d => Φ z w))
    (hΦz : ∀ v : Geometry.X d, Differentiable ℝ (fun y : Geometry.X d => Φ y v))
    (z v : Geometry.X d) (j : Fin d) :
    ((E (z + t • v) j : ℝ) : ℂ) * CoordSobolev.shiftedVelocityDeriv t Φ z v j
      = CoordSobolev.shiftedVelocityDeriv t
          (fun z' v' => ((E (z' + t • v') j : ℝ) : ℂ) * Φ z' v') z v j := by
  have hofR : Differentiable ℝ (fun x : Geometry.X d => ((E x j : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (hE j)
  have hfv : DifferentiableAt ℝ
      (fun w : Geometry.X d => ((E (z + t • w) j : ℝ) : ℂ)) v :=
    (hofR.comp ((differentiable_const z).add (differentiable_id.const_smul t))).differentiableAt
  have hfz : DifferentiableAt ℝ
      (fun y : Geometry.X d => ((E (y + t • v) j : ℝ) : ℂ)) z :=
    (hofR.comp (differentiable_id.add_const (t • v))).differentiableAt
  rw [shiftedVelocityDeriv_mul t (fun z' v' => ((E (z' + t • v') j : ℝ) : ℂ)) Φ z v j hfv hfz
      (hΦv z v) (hΦz v z),
    shiftedVelocityDeriv_realTransport_eq_zero hE t z v j, zero_mul, zero_add]

/-! ## The packet's lift and its squared modulus -/

/-- `‖u‖²` as a complex-valued function is `conj u · u`, which is what makes its differentiability
elementary. -/
theorem normSqC_eq_conj_mul (u : Geometry.X d → Geometry.X d → ℂ) (z v : Geometry.X d) :
    RegularizedVP.normSqC u z v = conj (u z v) * u z v := by
  rw [RegularizedVP.normSqC, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

namespace Packet

variable (hτ : 0 < τ) (P : Packet d τ)

theorem differentiable_boxLift_vel (z : Geometry.X d) :
    Differentiable ℝ (fun w : Geometry.X d => P.boxLift hτ z w) := by
  have hfun : (fun w : Geometry.X d => P.boxLift hτ z w)
      = fun w : Geometry.X d => ∑ ℓ ∈ P.S,
        boxMode ℓ z * (P.Φ ℓ).toVel hτ (CoordSobolev.toEuclid d w) := rfl
  rw [hfun]
  exact Differentiable.fun_sum fun ℓ _ =>
    (((P.Φ ℓ).toVel hτ).differentiable.comp
      (CoordSobolev.toEuclid d).differentiable).const_mul _

theorem differentiable_boxLift_pos (v : Geometry.X d) :
    Differentiable ℝ (fun y : Geometry.X d => P.boxLift hτ y v) := by
  have hfun : (fun y : Geometry.X d => P.boxLift hτ y v)
      = fun y : Geometry.X d => ∑ ℓ ∈ P.S,
        UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y)
          * (P.Φ ℓ).toVel hτ (CoordSobolev.toEuclid d v) := rfl
  rw [hfun]
  exact fun y => DifferentiableAt.fun_sum fun ℓ _ =>
    (hasFDerivAt_mFourier_boxToTorus_mul ℓ _ y).differentiableAt

theorem differentiable_normSqC_vel (z : Geometry.X d) :
    Differentiable ℝ (fun w : Geometry.X d => RegularizedVP.normSqC (P.boxLift hτ) z w) := by
  have hfun : (fun w : Geometry.X d => RegularizedVP.normSqC (P.boxLift hτ) z w)
      = fun w : Geometry.X d => conj (P.boxLift hτ z w) * P.boxLift hτ z w :=
    funext fun w => normSqC_eq_conj_mul _ z w
  rw [hfun]
  exact (((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiable).comp
    (P.differentiable_boxLift_vel hτ z)).mul (P.differentiable_boxLift_vel hτ z)

theorem differentiable_normSqC_pos (v : Geometry.X d) :
    Differentiable ℝ (fun y : Geometry.X d => RegularizedVP.normSqC (P.boxLift hτ) y v) := by
  have hfun : (fun y : Geometry.X d => RegularizedVP.normSqC (P.boxLift hτ) y v)
      = fun y : Geometry.X d => conj (P.boxLift hτ y v) * P.boxLift hτ y v :=
    funext fun y => normSqC_eq_conj_mul _ y v
  rw [hfun]
  exact (((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiable).comp
    (P.differentiable_boxLift_pos hτ v)).mul (P.differentiable_boxLift_pos hτ v)

end Packet

/-! ## The mode decomposition of the drift integrand -/

/-- The field's two conjugate modes, written out: `E_j(x) = ∑_{e ∈ {ℓ₀,−ℓ₀}} e^{i⟪e,x⟫} Ê_j(e)`.

This is the finite-sum form of `ofReal_witEfield`, which the decomposition needs mode by mode. -/
theorem ofReal_witEfield_sum (ℓ₀ : Fin d → ℤ) (x : Geometry.X d) (j : Fin d) :
    ((witEfield ℓ₀ x j : ℝ) : ℂ)
      = ∑ e ∈ ({ℓ₀, -ℓ₀} : Finset (Fin d → ℤ)),
          boxMode e x * fieldSymbol (witW (d := d)) (witRho ℓ₀) e j := by
  classical
  rw [ofReal_witEfield, Background.fieldOfCoeff_apply_eq_torusSynthesis
      (summable_norm_fieldSymbol_wit ℓ₀) _ j, Background.torusSynthesis,
    tsum_eq_sum (s := ({ℓ₀, -ℓ₀} : Finset (Fin d → ℤ))) fun l hl => by
      rw [fieldSymbol_wit_eq_zero ℓ₀ l (fun h => hl (by simp [h])) (fun h => hl (by simp [h]))]
      change UnitAddTorus.mFourier l (Internal.TorusBox.boxToTorus x) * (0 : ℂ) = 0
      rw [mul_zero]]
  rfl

/-- The squared modulus of a packet's lift, mode by mode: the modes pair up as `ℓ − ℓ'` and the
velocity factor is `conj φ_{ℓ'} · φ_ℓ`, again a Schwartz map. -/
theorem normSqC_boxLift_apply (hτ : 0 < τ) (P : Packet d τ) (z v : Geometry.X d) :
    RegularizedVP.normSqC (P.boxLift hτ) z v
      = ∑ ℓ' ∈ P.S, ∑ ℓ ∈ P.S, boxMode (ℓ - ℓ') z
          * schwartzMul (CylinderFourier.conjCLM d ((P.Φ ℓ').toVel hτ)) ((P.Φ ℓ).toVel hτ)
              (CoordSobolev.toEuclid d v) := by
  have hlift : P.boxLift hτ z v
      = ∑ ℓ ∈ P.S, boxMode ℓ z * (P.Φ ℓ).toVel hτ (CoordSobolev.toEuclid d v) := rfl
  rw [normSqC_eq_conj_mul, hlift, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ℓ' _ => Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_mul, ← boxMode_neg, schwartzMul_apply, CylinderFourier.conjCLM_apply,
    show ℓ - ℓ' = -ℓ' + ℓ from by abel, boxMode_add]
  ring

/-- The index of the drift decomposition: one field mode `e ∈ {ℓ₀, −ℓ₀}` and two profile modes. -/
def driftIndex (P : Packet d τ) (ℓ₀ : Fin d → ℤ) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) :=
  ({ℓ₀, -ℓ₀} : Finset (Fin d → ℤ)) ×ˢ P.S ×ˢ P.S

/-- The position mode of the drift decomposition's `i`-th term: `e + (ℓ − ℓ')`. -/
def driftMode (i : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) : Fin d → ℤ :=
  i.1 + (i.2.2 - i.2.1)

/-- The velocity factor of the drift decomposition's `i`-th term, as a **Schwartz map**: the field
coefficient times the transport chirp times `conj φ_{ℓ'} · φ_ℓ`.

The chirp is where the shear enters, and it is a temperate multiplier — which is exactly why `t`
may be arbitrary. -/
def driftVel (hτ : 0 < τ) (P : Packet d τ) (ℓ₀ : Fin d → ℤ) (t : ℝ) (j : Fin d)
    (i : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  fieldSymbol (witW (d := d)) (witRho ℓ₀) i.1 j •
    CylinderFourier.chirpMulCLM (t • CylinderFourier.latticeToEuclidean i.1)
      (schwartzMul (CylinderFourier.conjCLM d ((P.Φ i.2.1).toVel hτ)) ((P.Φ i.2.2).toVel hτ))

theorem driftVel_apply (hτ : 0 < τ) (P : Packet d τ) (ℓ₀ : Fin d → ℤ) (t : ℝ) (j : Fin d)
    (i : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) (V : EuclideanSpace ℝ (Fin d)) :
    driftVel hτ P ℓ₀ t j i V
      = fieldSymbol (witW (d := d)) (witRho ℓ₀) i.1 j
        * (CylinderFourier.chirp (t • CylinderFourier.latticeToEuclidean i.1) V
          * schwartzMul (CylinderFourier.conjCLM d ((P.Φ i.2.1).toVel hτ))
              ((P.Φ i.2.2).toVel hτ) V) := by
  rw [driftVel, SchwartzMap.smul_apply, smul_eq_mul, CylinderFourier.chirpMulCLM_apply]

/-- The `i`-th term of the drift decomposition: a mode ⊗ Schwartz term, which is precisely the
shape `Witness/Drift/Modes.lean` knows how to integrate. -/
def driftTerm (hτ : 0 < τ) (P : Packet d τ) (ℓ₀ : Fin d → ℤ) (t : ℝ) (j : Fin d)
    (i : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) : Geometry.X d → Geometry.X d → ℂ :=
  fun z v => boxMode (driftMode i) z * driftVel hτ P ℓ₀ t j i (CoordSobolev.toEuclid d v)

/-- **The decomposition.** The drift integrand `E_j(z+tv) · ‖u‖²` at packet data is a **finite sum
of mode ⊗ Schwartz terms**.

Three inputs: the field's two modes (`ofReal_witEfield_sum`), the shear split of a mode into a
position mode times a velocity chirp (`boxMode_transport`), and the mode pairing of `‖u‖²`
(`normSqC_boxLift_apply`).  Nothing here inspects `t`. -/
theorem drift_integrand_decomp (hτ : 0 < τ) (P : Packet d τ) (ℓ₀ : Fin d → ℤ) (t : ℝ) (j : Fin d)
    (z v : Geometry.X d) :
    ((witEfield ℓ₀ (z + t • v) j : ℝ) : ℂ) * RegularizedVP.normSqC (P.boxLift hτ) z v
      = ∑ i ∈ driftIndex P ℓ₀, driftTerm hτ P ℓ₀ t j i z v := by
  classical
  rw [driftIndex, Finset.sum_product]
  rw [ofReal_witEfield_sum, normSqC_boxLift_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun ℓ' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [boxMode_transport, driftTerm, driftMode, driftVel_apply, boxMode_add]
  ring

/-! ## V55 — the `v`-direction boundary flux -/

/-- The witness's field is bounded, uniformly on the whole cover: it is a trigonometric
polynomial. -/
theorem norm_witEfield_le (ℓ₀ : Fin d → ℤ) (x : Geometry.X d) :
    ‖witEfield ℓ₀ x‖ ≤ 2 * ‖(fun i => (ℓ₀ i : ℝ) : Geometry.X d)‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun j => ?_
  have hcoord : |((ℓ₀ j : ℝ))| ≤ ‖(fun i => (ℓ₀ i : ℝ) : Geometry.X d)‖ := by
    have h := norm_le_pi_norm (fun i => (ℓ₀ i : ℝ) : Geometry.X d) j
    rwa [Real.norm_eq_abs] at h
  have hsin : |Real.sin (witPhaseCLM ℓ₀ x)| ≤ 1 := Real.abs_sin_le_one _
  have hval : witEfield ℓ₀ x j = 2 * (ℓ₀ j : ℝ) * Real.sin (witPhaseCLM ℓ₀ x) := rfl
  rw [Real.norm_eq_abs, hval, abs_mul, abs_mul, abs_two]
  calc 2 * |((ℓ₀ j : ℝ))| * |Real.sin (witPhaseCLM ℓ₀ x)|
      ≤ 2 * |((ℓ₀ j : ℝ))| * 1 := by
        exact mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = 2 * |((ℓ₀ j : ℝ))| := by rw [mul_one]
    _ ≤ 2 * ‖(fun i => (ℓ₀ i : ℝ) : Geometry.X d)‖ := by linarith

/-- The change of norm is proper, so it takes the cocompact filter to the cocompact filter. -/
theorem tendsto_cocompact_toEuclid (d : ℕ) :
    Filter.Tendsto (CoordSobolev.toEuclid d) (Filter.cocompact (Geometry.X d))
      (Filter.cocompact (EuclideanSpace ℝ (Fin d))) :=
  le_of_eq (CoordSobolev.toEuclid d).toHomeomorph.map_cocompact

/-- A packet's lift vanishes at infinity in velocity: it is a finite trigonometric sum with
**Schwartz** velocity coefficients. -/
theorem Packet.tendsto_cocompact_boxLift (hτ : 0 < τ) (P : Packet d τ) (z : Geometry.X d) :
    Filter.Tendsto (fun v : Geometry.X d => P.boxLift hτ z v)
      (Filter.cocompact (Geometry.X d)) (nhds 0) := by
  have hfun : (fun v : Geometry.X d => P.boxLift hτ z v)
      = fun v : Geometry.X d => ∑ ℓ ∈ P.S,
        boxMode ℓ z * (P.Φ ℓ).toVel hτ (CoordSobolev.toEuclid d v) := rfl
  have hterm : ∀ ℓ : Fin d → ℤ, Filter.Tendsto
      (fun v : Geometry.X d => boxMode ℓ z * (P.Φ ℓ).toVel hτ (CoordSobolev.toEuclid d v))
      (Filter.cocompact (Geometry.X d)) (nhds 0) := by
    intro ℓ
    have h0 := ((P.Φ ℓ).toVel hτ).tendsto_cocompact.comp (tendsto_cocompact_toEuclid d)
    simpa using h0.const_mul (boxMode ℓ z)
  rw [hfun]
  simpa using tendsto_finset_sum P.S fun ℓ _ => hterm ℓ

/-- **V55.** `MainData`'s `hdecay`: the weighted `v`-boundary flux tends to `0` at infinity.

`‖u‖²` decays because each velocity fibre is Schwartz; the field is bounded because it is a
trigonometric polynomial.  No property of `t` is used. -/
theorem vDecayFlux_packet (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) (ℓ₀ : Fin d → ℤ) :
    RegularizedVP.VDecayFlux t (witFdrift t ℓ₀) (P.boxLift hτ) := by
  intro z
  set C : ℝ := 2 * ‖(fun i => (ℓ₀ i : ℝ) : Geometry.X d)‖ with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have hbound : ∀ v : Geometry.X d,
      ‖(‖P.boxLift hτ z v‖ ^ 2) • witFdrift t ℓ₀ z v‖ ≤ ‖P.boxLift hτ z v‖ ^ 2 * C := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_witEfield_le ℓ₀ (z + t • v)) (by positivity)
  have hlimit : Filter.Tendsto (fun v : Geometry.X d => ‖P.boxLift hτ z v‖ ^ 2 * C)
      (Filter.cocompact (Geometry.X d)) (nhds 0) := by
    have hnorm : Filter.Tendsto (fun v : Geometry.X d => ‖P.boxLift hτ z v‖)
        (Filter.cocompact (Geometry.X d)) (nhds 0) := by
      simpa using (P.tendsto_cocompact_boxLift hτ z).norm
    simpa using (hnorm.pow 2).mul_const C
  exact squeeze_zero_norm hbound hlimit

/-! ## V56 — the integration by parts -/

/-- Each term of the drift decomposition integrates to `0` over the fundamental domain, in real
part — the two one-leg vanishing statements of `Witness/Drift/Modes.lean`, at this term. -/
theorem integral_boxProd_re_driftTerm (hτ : 0 < τ) (P : Packet d τ) (ℓ₀ : Fin d → ℤ) (t : ℝ)
    (j : Fin d) (i : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) :
    (∫ p, (CoordSobolev.shiftedVelocityDeriv t (driftTerm hτ P ℓ₀ t j i) p.1 p.2 j).re
      ∂(boxProdMeasure d)) = 0 := by
  have hint := integrable_boxProd_shiftedVelocityDeriv_boxModeTerm t (driftMode i)
    (driftVel hτ P ℓ₀ t j i) j
  have hcx := integral_boxProd_shiftedVelocityDeriv_boxModeTerm t (driftMode i)
    (driftVel hτ P ℓ₀ t j i) j
  have hre : (∫ p, (CoordSobolev.shiftedVelocityDeriv t (driftTerm hτ P ℓ₀ t j i) p.1 p.2 j).re
        ∂(boxProdMeasure d))
      = (∫ p, CoordSobolev.shiftedVelocityDeriv t (driftTerm hτ P ℓ₀ t j i) p.1 p.2 j
          ∂(boxProdMeasure d)).re :=
    Complex.reCLM.integral_comp_comm hint
  rw [hre]
  rw [show (∫ p, CoordSobolev.shiftedVelocityDeriv t (driftTerm hτ P ℓ₀ t j i) p.1 p.2 j
      ∂(boxProdMeasure d)) = 0 from hcx, Complex.zero_re]

theorem integrable_boxProd_re_driftTerm (hτ : 0 < τ) (P : Packet d τ) (ℓ₀ : Fin d → ℤ) (t : ℝ)
    (j : Fin d) (i : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) :
    Integrable (fun p : Geometry.X d × Geometry.X d =>
        (CoordSobolev.shiftedVelocityDeriv t (driftTerm hτ P ℓ₀ t j i) p.1 p.2 j).re)
      (boxProdMeasure d) :=
  (integrable_boxProd_shiftedVelocityDeriv_boxModeTerm t (driftMode i)
    (driftVel hτ P ℓ₀ t j i) j).re

/-- Each term of the decomposition is differentiable in the velocity block. -/
theorem differentiableAt_driftTerm_vel (hτ : 0 < τ) (P : Packet d τ) (ℓ₀ : Fin d → ℤ) (t : ℝ)
    (j : Fin d) (i : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) (z v : Geometry.X d) :
    DifferentiableAt ℝ (fun w : Geometry.X d => driftTerm hτ P ℓ₀ t j i z w) v :=
  (((driftVel hτ P ℓ₀ t j i).differentiable.comp
    (CoordSobolev.toEuclid d).differentiable).const_mul _).differentiableAt

/-- Each term of the decomposition is differentiable in the position block. -/
theorem differentiableAt_driftTerm_pos (hτ : 0 < τ) (P : Packet d τ) (ℓ₀ : Fin d → ℤ) (t : ℝ)
    (j : Fin d) (i : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) (z v : Geometry.X d) :
    DifferentiableAt ℝ (fun y : Geometry.X d => driftTerm hτ P ℓ₀ t j i y v) z :=
  (hasFDerivAt_mFourier_boxToTorus_mul (driftMode i)
    (driftVel hτ P ℓ₀ t j i (CoordSobolev.toEuclid d v)) z).differentiableAt

/-- **V56 — the integration-by-parts gate, discharged.**

`MainData`'s `hIBP`, at the witness's drift field and the packet's lift, at **arbitrary `t`**.
Gate **G-T(a)**; the fallback G-T(c) (carrying `hIBP`) is not taken.

The right-hand side is `0` because `𝒟ₜ` annihilates the free-transport pullback
(`shiftedDivergence_realTransport_eq_zero`).  The left-hand side is `0` because the field slides
inside `𝒟ₜ` (`shiftedVelocityDeriv_pullback_mul`), leaving the integral of a total `𝒟ₜ`-derivative
of a finite sum of mode ⊗ Schwartz terms, each of which integrates to zero by
`integral_boxProd_re_driftTerm`.

`0 < d` is inherited from `fundamentalDomain_ae_eq`; see the module docstring. -/
theorem shiftedDivIBP_packet (hd : 0 < d) (hτ : 0 < τ) (P : Packet d τ) (t : ℝ)
    (ℓ₀ : Fin d → ℤ) :
    RegularizedVP.ShiftedDivIBP (2 * Real.pi) t (witFdrift t ℓ₀) (P.boxLift hτ) := by
  classical
  have hdiv : ∀ z v : Geometry.X d, CoordSobolev.shiftedDivergence t
      (fun z' v' j => ((witFdrift t ℓ₀ z' v' j : ℝ) : ℂ)) z v = 0 := fun z v =>
    shiftedDivergence_realTransport_eq_zero (differentiable_witEfield ℓ₀) t z v
  have hpt : ∀ p : Geometry.X d × Geometry.X d,
      (∑ j : Fin d, witFdrift t ℓ₀ p.1 p.2 j
          * (CoordSobolev.shiftedVelocityDeriv t
              (RegularizedVP.normSqC (P.boxLift hτ)) p.1 p.2 j).re)
        = ∑ j : Fin d, ∑ i ∈ driftIndex P ℓ₀,
            (CoordSobolev.shiftedVelocityDeriv t (driftTerm hτ P ℓ₀ t j i) p.1 p.2 j).re := by
    intro p
    refine Finset.sum_congr rfl fun j _ => ?_
    have hslide := shiftedVelocityDeriv_pullback_mul t (differentiable_witEfield ℓ₀)
      (P.differentiable_normSqC_vel hτ) (P.differentiable_normSqC_pos hτ) p.1 p.2 j
    have hfun : (fun z' v' : Geometry.X d =>
          ((witEfield ℓ₀ (z' + t • v') j : ℝ) : ℂ) * RegularizedVP.normSqC (P.boxLift hτ) z' v')
        = fun z' v' : Geometry.X d => ∑ i ∈ driftIndex P ℓ₀, driftTerm hτ P ℓ₀ t j i z' v' :=
      funext fun z' => funext fun v' => drift_integrand_decomp hτ P ℓ₀ t j z' v'
    have hre : witFdrift t ℓ₀ p.1 p.2 j
        * (CoordSobolev.shiftedVelocityDeriv t
            (RegularizedVP.normSqC (P.boxLift hτ)) p.1 p.2 j).re
        = (((witEfield ℓ₀ (p.1 + t • p.2) j : ℝ) : ℂ)
            * CoordSobolev.shiftedVelocityDeriv t
              (RegularizedVP.normSqC (P.boxLift hτ)) p.1 p.2 j).re :=
      (Complex.re_ofReal_mul _ _).symm
    rw [hre, hslide, hfun,
      shiftedVelocityDeriv_finset_sum t (driftIndex P ℓ₀) (driftTerm hτ P ℓ₀ t j) p.1 p.2 j
        (fun i _ => differentiableAt_driftTerm_vel hτ P ℓ₀ t j i p.1 p.2)
        (fun i _ => differentiableAt_driftTerm_pos hτ P ℓ₀ t j i p.1 p.2),
      Complex.re_sum]
  have hrhs : (∫ p in RegularizedVP.fundamentalDomain d (2 * Real.pi),
      (CoordSobolev.shiftedDivergence t
        (fun z' v' j => ((witFdrift t ℓ₀ z' v' j : ℝ) : ℂ)) p.1 p.2).re
          * ‖P.boxLift hτ p.1 p.2‖ ^ 2) = 0 := by
    simp [hdiv]
  rw [RegularizedVP.ShiftedDivIBP, hrhs, neg_zero]
  simp only [hpt]
  rw [integral_fundamentalDomain_eq_boxProd hd,
    MeasureTheory.integral_finset_sum Finset.univ fun j _ =>
      MeasureTheory.integrable_finset_sum _ fun i _ =>
        integrable_boxProd_re_driftTerm hτ P ℓ₀ t j i]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [MeasureTheory.integral_finset_sum _ fun i _ => integrable_boxProd_re_driftTerm hτ P ℓ₀ t j i]
  exact Finset.sum_eq_zero fun i _ => integral_boxProd_re_driftTerm hτ P ℓ₀ t j i

end

end LandauDamping.Nonlinear.Witness
