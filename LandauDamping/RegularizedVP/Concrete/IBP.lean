import LandauDamping.RegularizedVP.SkewCancellation

/-!
# Discharging the integration-by-parts gate `ShiftedDivIBP`

`RegularizedVP.ShiftedDivIBP P t F u` is one of the four gate propositions of
`SkewCancellation.lean`: the identity

    ∫_{[0,P)^d × ℝ^d} ∑_j F_j · Re (𝒟ₜ‖u‖²)_j  =  − ∫_{[0,P)^d × ℝ^d} Re (𝒟ₜ·F) · ‖u‖²

over the fundamental domain, with **both** boundary fluxes vanishing.  This module turns it
from a hypothesis into a theorem, under smoothness, `P`-periodicity in `z`, and `L¹`
conditions on the cell.

## The two halves, and why only one of them needed a boundary hypothesis

`𝒟ₜ = ∇_v − t∇_z` has a `v`-half integrated over all of `ℝ^d` and a `z`-half integrated over
the bounded cell `[0,P)^d`, and the two are discharged by completely different arguments:

* **`v`-half — `integral_fderiv_eq_zero_of_integrable`.**  `∫_{ℝ^d} ∂_{v_j} G = 0` for a
  differentiable `G` with `G` and `∂_{v_j}G` both in `L¹(ℝ^d)`.  **No decay-at-infinity
  hypothesis appears.**  It is Mathlib's
  `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` at `g ≡ 1`: the constant function is
  globally differentiable, `fderiv` of a constant is `0`, and the identity collapses to
  `0 = −∫ ∂_{v_j}G`.  Integrability of the derivative already encodes everything the flux
  at infinity was there to provide — which is exactly why `VDecayFlux` is **not** among the
  hypotheses of `shiftedDivIBP_of_integrable`.  The gate stays in `SkewCancellation.lean`
  (`l2_skew_cancellation` is stated for a general field and lift, where nothing supplies the
  `L¹` conditions), but it is no longer a *necessary* input for the concrete instance.
* **`z`-half — `integral_box_fderiv_z_eq_zero`.**  `∫_{[0,P)^d} ∂_{z_j} G = 0` for a `C¹`
  field that is `P`-periodic in the `j`-th coordinate.  Here there *is* a boundary, and the
  hypothesis that kills it is periodicity.  The coordinate is peeled off the box by
  Mathlib's divergence theorem `integral_divergence_of_hasFDerivAt_off_countable'` applied
  to the vector field supported in the single direction `j`; the two surviving face
  integrals differ by the shift `Fin.insertNth j 0 y + Pi.single j P = Fin.insertNth j P y`,
  so periodicity cancels them.

## The Pi-order `Set.Ico`, and what happens at `d = 0`

**`Set.Ico (0 : X d) (fun _ => P)` is not the pointwise half-open box.**  `X d` carries the
*product* order, in which `z < b` unfolds to `z ≤ b ∧ ¬ b ≤ z`, so the `z`-block of
`fundamentalDomain d P` is the **closed** box `[0,P]^d` minus its single top corner
`(P,…,P)` — not `Set.univ.pi fun _ => Set.Ico 0 P`.  Two consequences, both load-bearing
below:

* the `Ico → Icc` passage the divergence theorem needs is `Set.Icc_diff_right` plus
  `measure_singleton` (one point, no atoms in positive dimension), **not** a pi-box `ae`
  lemma — `Set.pi_univ_Ico` does not exist, and cannot, since the inclusion goes one way only;
* at `d = 0` the block is **empty**, because the unique point of `X 0` is its own upper bound,
  so `z < b` is false.  Verified directly: `Set.Ico (0 : X 0) (fun _ => P) = ∅` and hence
  `fundamentalDomain 0 P = ∅`.

`0 < d` is therefore carried on `integral_box_fderiv_z_eq_zero` and
`shiftedDivIBP_of_integrable` (risk `R3` of the `P16` blueprint; register entry
`MATH-P08-witness-dim-positive` records the same seam for the nonvacuity witness).  What the
`d = 0` check actually shows is milder than `R3` feared: `integral_box_fderiv_z_eq_zero` is
not even *statable* at `d = 0` (`Fin 0` has no `j`), and `ShiftedDivIBP P t F u` at `d = 0` is
**true** unconditionally — both of its integrands are empty sums, so the identity reads
`0 = −0`.  So `0 < d` is a requirement of the *route* (the divergence theorem needs the
ambient type in the form `Fin (n+1) → ℝ`), not a repair of a false claim.  Item 31 needs no
dimension hypothesis at all: it integrates over the whole space and is vacuous in `j` at
`d = 0`.  At `d = 1` the cell is genuinely nondegenerate — `volume (Set.Ico (0 : X 1)
(fun _ => P)) = ENNReal.ofReal P` — and both items instantiate.

## The integrability package

`ShiftedDivIBPIntegrable` is *exactly* what the proof consumes and nothing more:

* the two integrands of `ShiftedDivIBP` itself are `L¹` on the cell — without this the
  identity cannot even be split into its two sides;
* per direction `j`, the weighted density `F_j‖u‖²` and its two directional derivatives
  `∂_{v_j}(F_j‖u‖²)`, `∂_{z_j}(F_j‖u‖²)` are `L¹` on the cell.

That is `2 + 3d` conditions.  The density itself is needed because item 31 wants `G ∈ L¹` as
well as `∂G ∈ L¹`; the two derivatives are needed separately because `∇_v` and `−t∇_z` are
discharged by different arguments in different Fubini orders, so their integrals must exist
separately whenever `t ≠ 0`; and the two gate integrands are needed because `∫(A+B) = 0` only
gives `∫A = −∫B` once `A` and `B` are separately integrable.  For the concrete `pullbackField`
of `P16` every one of them reduces to `‖u‖² ∈ L¹` and `‖u‖·‖∇u‖ ∈ L¹` on the cell, because `F`
and `∇F` are bounded (a finite Fourier sum).
-/

open Geometry MeasureTheory CoordSobolev
open scoped ComplexConjugate BigOperators

noncomputable section

namespace RegularizedVP

variable {d : ℕ}

/-! ## The `v`-direction: a full-space derivative integrates to zero, with no decay hypothesis -/

/-- **Item 31.** The integral of a directional derivative over *all* of `X d` vanishes as soon
as the function and that derivative are both `L¹`.

Regime: every `d`, every coordinate direction `j`, every differentiable `G : X d → ℝ` with
`G` and `∂_{x_j}G` in `L¹(volume)`.  The domain is the whole space, so there is no boundary and
**no decay-at-infinity hypothesis** — that is the point of the statement, and it is what
makes `VDecayFlux` unnecessary for the concrete instance of `ShiftedDivIBP`.

Proof: Mathlib's integration-by-parts identity
`∫ f · ∂g = −∫ (∂f) · g` at `f := G`, `g := 1`.  The left side vanishes because `∂1 = 0`, so
the right side does too. -/
theorem integral_fderiv_eq_zero_of_integrable {G : X d → ℝ}
    (hG : Differentiable ℝ G) (j : Fin d) (h1 : Integrable G)
    (h2 : Integrable (fun w : X d => fderiv ℝ G w (Pi.single j (1 : ℝ)))) :
    ∫ w : X d, fderiv ℝ G w (Pi.single j (1 : ℝ)) = 0 := by
  have hf'g : Integrable (fun w : X d =>
      fderiv ℝ G w (Pi.single j (1 : ℝ)) * (1 : ℝ)) (volume : Measure (X d)) := by
    simpa using h2
  have hfg' : Integrable (fun w : X d =>
      G w * fderiv ℝ (fun _ : X d => (1 : ℝ)) w (Pi.single j (1 : ℝ)))
      (volume : Measure (X d)) := by
    simp
  have hfg : Integrable (fun w : X d => G w * (1 : ℝ)) (volume : Measure (X d)) := by
    simpa using h1
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (X d))) (f := G) (g := fun _ : X d => (1 : ℝ))
    (v := Pi.single j (1 : ℝ)) hf'g hfg' hfg (fun x _ => hG x)
    (fun x _ => differentiableAt_const (1 : ℝ))
  have h0 : (∫ x : X d, G x * fderiv ℝ (fun _ : X d => (1 : ℝ)) x (Pi.single j (1 : ℝ))) = 0 := by
    simp [fderiv_fun_const]
  rw [h0] at key
  simp only [mul_one] at key
  linarith

/-! ## The `z`-direction: the periodic box -/

/-- Inserting `P` in the `j`-th slot is the same as inserting `0` and then shifting the
`j`-th coordinate by `P`.  This is the algebraic step that lets `P`-periodicity see the two
faces of the box `[0,P]^d` as the same point. -/
theorem insertNth_zero_add_single {n : ℕ} (j : Fin (n + 1)) (P : ℝ) (y : X n) :
    (j.insertNth (0 : ℝ) y : X (n + 1)) + Pi.single j P = j.insertNth P y := by
  funext i
  rcases eq_or_ne i j with rfl | hij
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp [Fin.insertNth_apply_succAbove]

/-- **Sub-item of 32: the boundary cancels.**  For a field `P`-periodic in the `j`-th
coordinate the two faces `x_j = P` and `x_j = 0` of the box carry the same values. -/
theorem periodic_boundary_cancel {n : ℕ} {P : ℝ} {G : X (n + 1) → ℝ} (j : Fin (n + 1))
    (hper : ∀ z : X (n + 1), G (z + Pi.single j P) = G z) (y : X n) :
    G (j.insertNth P y) = G (j.insertNth 0 y) := by
  rw [← insertNth_zero_add_single j P y, hper]

/-- **Sub-item of 32: peel the `j`-th coordinate off the box.**  For a `C¹` field `G` the
integral of `∂_{x_j}G` over the closed box `[0,P]^{n+1}` is the difference of the integrals of
`G` over the two faces `x_j = P` and `x_j = 0`.

This is Mathlib's divergence theorem applied to the vector field whose only nonzero component
is the `j`-th, namely `G` itself: the divergence reduces to `∂_{x_j}G` and all faces except
the two `j`-faces contribute `0`. -/
theorem boxIntegral_split_coord {n : ℕ} {P : ℝ} (hP : 0 ≤ P) {G : X (n + 1) → ℝ}
    (hG : ContDiff ℝ 1 G) (j : Fin (n + 1)) :
    (∫ w in Set.Icc (0 : X (n + 1)) (fun _ => P), fderiv ℝ G w (Pi.single j (1 : ℝ)))
      = (∫ y in Set.Icc ((0 : X (n + 1)) ∘ j.succAbove) ((fun _ => P) ∘ j.succAbove),
            G (j.insertNth P y))
        - ∫ y in Set.Icc ((0 : X (n + 1)) ∘ j.succAbove) ((fun _ => P) ∘ j.succAbove),
            G (j.insertNth 0 y) := by
  classical
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hle : (0 : X (n + 1)) ≤ (fun _ => P) := fun _ => hP
  have hcont : Continuous fun x : X (n + 1) => fderiv ℝ G x (Pi.single j (1 : ℝ)) :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiv : ∀ x : X (n + 1),
      (∑ i : Fin (n + 1),
          (if i = j then (fun x : X (n + 1) => fderiv ℝ G x)
            else 0 : X (n + 1) → (X (n + 1) →L[ℝ] ℝ)) x (Pi.single i (1 : ℝ)))
        = fderiv ℝ G x (Pi.single j (1 : ℝ)) := by
    intro x
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hij => by simp [hij])]
    simp
  have Hc : ∀ i : Fin (n + 1),
      ContinuousOn (if i = j then G else 0 : X (n + 1) → ℝ)
        (Set.Icc (0 : X (n + 1)) (fun _ => P)) := by
    intro i
    by_cases h : i = j
    · simp only [if_pos h]; exact hG.continuous.continuousOn
    · simp only [if_neg h]; exact continuousOn_const
  have Hd : ∀ x ∈ (Set.univ.pi fun i : Fin (n + 1) =>
        Set.Ioo ((0 : X (n + 1)) i) ((fun _ => P) i)) \ (∅ : Set (X (n + 1))),
      ∀ i : Fin (n + 1),
        HasFDerivAt (if i = j then G else 0 : X (n + 1) → ℝ)
          ((if i = j then (fun x : X (n + 1) => fderiv ℝ G x) else 0 :
            X (n + 1) → (X (n + 1) →L[ℝ] ℝ)) x) x := by
    intro x _ i
    by_cases h : i = j
    · simp only [if_pos h]; exact (hGd x).hasFDerivAt
    · simp only [if_neg h]; exact hasFDerivAt_const (0 : ℝ) x
  have Hi : IntegrableOn (fun x : X (n + 1) =>
      ∑ i : Fin (n + 1), (if i = j then (fun x : X (n + 1) => fderiv ℝ G x) else 0 :
        X (n + 1) → (X (n + 1) →L[ℝ] ℝ)) x (Pi.single i (1 : ℝ)))
      (Set.Icc (0 : X (n + 1)) (fun _ => P)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    simp only [hdiv]
    exact hcont.continuousOn
  have key := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (0 : X (n + 1)) (fun _ => P) hle
    (fun i => if i = j then G else 0)
    (fun i => if i = j then (fun x : X (n + 1) => fderiv ℝ G x) else 0)
    ∅ Set.countable_empty Hc Hd Hi
  have hvanish : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), i ≠ j →
      ((∫ y in Set.Icc ((0 : X (n + 1)) ∘ i.succAbove) ((fun _ => P) ∘ i.succAbove),
          (if i = j then G else 0 : X (n + 1) → ℝ) (i.insertNth ((fun _ => P) i) y))
        - ∫ y in Set.Icc ((0 : X (n + 1)) ∘ i.succAbove) ((fun _ => P) ∘ i.succAbove),
            (if i = j then G else 0 : X (n + 1) → ℝ) (i.insertNth ((0 : X (n + 1)) i) y)) = 0 := by
    intro i _ hij
    simp [hij]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) hvanish] at key
  simp only [hdiv] at key
  simpa using key

/-- **Item 32.** The integral of `∂_{z_j}G` over the fundamental box `[0,P)^d` vanishes for a
`C¹` field that is `P`-periodic in the `j`-th coordinate.

Regime: `0 < d`, `0 < P`, every coordinate direction `j`, every `C¹` field `P`-periodic in
that direction.  The domain is the Pi-order box `Set.Ico (0 : X d) (fun _ => P)` — the closed
box minus its top corner — which is the `z`-block of `fundamentalDomain d P`.

`0 < d` is not decoration: at `d = 0` there is no `j : Fin 0` to speak of, and the
divergence-theorem route needs the ambient type in the form `Fin (n+1) → ℝ`.  `0 < P` is used
only for `0 ≤ P` (the box is nonempty and correctly oriented); the conclusion is also true,
trivially, for a degenerate box.

Proof: `boxIntegral_split_coord` peels the coordinate off the *closed* box, and
`periodic_boundary_cancel` kills the resulting boundary difference.  Half-open to closed is
a null-set change, `Measure.univ_pi_Ico_ae_eq_Icc`. -/
theorem integral_box_fderiv_z_eq_zero (hd : 0 < d) {P : ℝ} (hP : 0 < P)
    {G : X d → ℝ} (j : Fin d) (hG : ContDiff ℝ 1 G)
    (hper : ∀ z : X d, G (z + Pi.single j P) = G z) :
    ∫ w in Set.Ico (0 : X d) (fun _ => P), fderiv ℝ G w (Pi.single j (1 : ℝ)) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hae : Set.Ico (0 : X (n + 1)) (fun _ => P)
      =ᵐ[(volume : Measure (X (n + 1)))] Set.Icc (0 : X (n + 1)) (fun _ => P) := by
    -- In the **Pi order** `Set.Ico a b` is the closed box minus its single top corner `b`
    -- (`z < b` is `z ≤ b ∧ ¬ b ≤ z`, not the pointwise strict inequality), so the two domains
    -- differ by one point and `volume` has no atoms in positive dimension.
    rw [← Set.Icc_diff_right]
    exact MeasureTheory.diff_ae_eq_self.mpr
      (measure_mono_null Set.inter_subset_right (measure_singleton _))
  rw [MeasureTheory.setIntegral_congr_set hae, boxIntegral_split_coord hP.le hG j]
  simp only [periodic_boundary_cancel j hper]
  simp

/-! ## Real parts of the shifted operators on real-valued data -/

/-- The real part of a directional derivative of `ofReal ∘ N` is the directional derivative of
`N`.  The bridge between `normSqC` (which is `ℂ`-valued, as `shiftedVelocityDeriv` demands)
and the real analysis the integration by parts is done in. -/
theorem re_fderiv_ofReal {N : X d → ℝ} {x : X d} (hN : DifferentiableAt ℝ N x) (h : X d) :
    (fderiv ℝ (fun w : X d => ((N w : ℝ) : ℂ)) x h).re = fderiv ℝ N x h := by
  have hcomp : HasFDerivAt (fun w : X d => ((N w : ℝ) : ℂ))
      ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (fderiv ℝ N x)) x :=
    (Complex.ofRealCLM.hasFDerivAt (x := N x)).comp x hN.hasFDerivAt
  rw [hcomp.fderiv]
  simp

/-- `Re (𝒟ₜ‖u‖²)_j` in purely real terms: the shifted derivative of the real function
`‖u‖²`. -/
theorem re_shiftedVelocityDeriv_normSqC (t : ℝ) {u : X d → X d → ℂ} {z v : X d} (j : Fin d)
    (hv : DifferentiableAt ℝ (fun w : X d => ‖u z w‖ ^ 2) v)
    (hz : DifferentiableAt ℝ (fun y : X d => ‖u y v‖ ^ 2) z) :
    (shiftedVelocityDeriv t (normSqC u) z v j).re
      = fderiv ℝ (fun w : X d => ‖u z w‖ ^ 2) v (Pi.single j (1 : ℝ))
        - t * fderiv ℝ (fun y : X d => ‖u y v‖ ^ 2) z (Pi.single j (1 : ℝ)) := by
  rw [shiftedVelocityDeriv_def, Complex.sub_re, Complex.re_ofReal_mul,
    show (fun w : X d => normSqC u z w) = (fun w : X d => ((‖u z w‖ ^ 2 : ℝ) : ℂ)) from rfl,
    show (fun y : X d => normSqC u y v) = (fun y : X d => ((‖u y v‖ ^ 2 : ℝ) : ℂ)) from rfl,
    re_fderiv_ofReal hv, re_fderiv_ofReal hz]

/-- `Re (𝒟ₜ·F)` in purely real terms, for a **real** field `F` complexified componentwise. -/
theorem re_shiftedDivergence_ofReal (t : ℝ) {F : X d → X d → (Fin d → ℝ)} {z v : X d}
    (hv : ∀ j : Fin d, DifferentiableAt ℝ (fun w : X d => F z w j) v)
    (hz : ∀ j : Fin d, DifferentiableAt ℝ (fun y : X d => F y v j) z) :
    (shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) z v).re
      = ∑ j : Fin d, (fderiv ℝ (fun w : X d => F z w j) v (Pi.single j (1 : ℝ))
          - t * fderiv ℝ (fun y : X d => F y v j) z (Pi.single j (1 : ℝ))) := by
  rw [shiftedDivergence_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftedVelocityDeriv_def, Complex.sub_re, Complex.re_ofReal_mul,
    re_fderiv_ofReal (hv j), re_fderiv_ofReal (hz j)]

/-! ## The weighted density and the Leibniz splitting -/

/-- The `j`-th **weighted density** `F_j · ‖u‖²` on phase space.  This is the quantity whose
shifted divergence integrates to zero; `ShiftedDivIBP` is the Leibniz expansion of that
statement. -/
def ibpDensity (F : X d → X d → (Fin d → ℝ)) (u : X d → X d → ℂ) (j : Fin d) :
    X d × X d → ℝ := fun p => F p.1 p.2 j * ‖u p.1 p.2‖ ^ 2

theorem ibpDensity_apply (F : X d → X d → (Fin d → ℝ)) (u : X d → X d → ℂ) (j : Fin d)
    (p : X d × X d) : ibpDensity F u j p = F p.1 p.2 j * ‖u p.1 p.2‖ ^ 2 := rfl

/-- Leibniz in the velocity slot. -/
theorem fderiv_ibpDensity_v {F : X d → X d → (Fin d → ℝ)} {u : X d → X d → ℂ} (j : Fin d)
    (z v : X d)
    (hF : DifferentiableAt ℝ (fun w : X d => F z w j) v)
    (hu : DifferentiableAt ℝ (fun w : X d => ‖u z w‖ ^ 2) v) :
    fderiv ℝ (fun w : X d => ibpDensity F u j (z, w)) v (Pi.single j (1 : ℝ))
      = F z v j * fderiv ℝ (fun w : X d => ‖u z w‖ ^ 2) v (Pi.single j (1 : ℝ))
        + fderiv ℝ (fun w : X d => F z w j) v (Pi.single j (1 : ℝ)) * ‖u z v‖ ^ 2 := by
  rw [show (fun w : X d => ibpDensity F u j (z, w))
      = (fun w : X d => (fun w' : X d => F z w' j) w * (fun w' : X d => ‖u z w'‖ ^ 2) w) from rfl,
    fderiv_fun_mul hF hu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Leibniz in the position slot. -/
theorem fderiv_ibpDensity_z {F : X d → X d → (Fin d → ℝ)} {u : X d → X d → ℂ} (j : Fin d)
    (z v : X d)
    (hF : DifferentiableAt ℝ (fun y : X d => F y v j) z)
    (hu : DifferentiableAt ℝ (fun y : X d => ‖u y v‖ ^ 2) z) :
    fderiv ℝ (fun y : X d => ibpDensity F u j (y, v)) z (Pi.single j (1 : ℝ))
      = F z v j * fderiv ℝ (fun y : X d => ‖u y v‖ ^ 2) z (Pi.single j (1 : ℝ))
        + fderiv ℝ (fun y : X d => F y v j) z (Pi.single j (1 : ℝ)) * ‖u z v‖ ^ 2 := by
  rw [show (fun y : X d => ibpDensity F u j (y, v))
      = (fun y : X d => (fun y' : X d => F y' v j) y * (fun y' : X d => ‖u y' v‖ ^ 2) y) from rfl,
    fderiv_fun_mul hF hu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-! ## The integrability package -/

/-- **The `L¹` conditions `shiftedDivIBP_of_integrable` actually consumes**, and nothing more.

* `.1` — the left integrand of `ShiftedDivIBP` is `L¹` on the cell;
* `.2.1` — the right integrand of `ShiftedDivIBP` is `L¹` on the cell;
* `.2.2 j` — the weighted density `F_j‖u‖²` and its two directional derivatives
  `∂_{v_j}(F_j‖u‖²)` and `∂_{z_j}(F_j‖u‖²)` are `L¹` on the cell.

The density is there because the `v`-half (`integral_fderiv_eq_zero_of_integrable`) needs
`G ∈ L¹` alongside `∂G ∈ L¹`; the two derivatives are separate conditions because `∇_v` and
`−t∇_z` are discharged in different Fubini orders and hence must be integrable separately
whenever `t ≠ 0`; and the two gate integrands are there because the proof establishes
`∫ (A + B) = 0` for `A` the left integrand and `B` the right one, which yields `∫A = −∫B`
only when `A` and `B` are separately `L¹`. -/
def ShiftedDivIBPIntegrable (P t : ℝ) (F : X d → X d → (Fin d → ℝ))
    (u : X d → X d → ℂ) : Prop :=
  IntegrableOn (fun p : X d × X d => ∑ j : Fin d,
      (F p.1 p.2 j) * (shiftedVelocityDeriv t (normSqC u) p.1 p.2 j).re)
      (fundamentalDomain d P)
    ∧ IntegrableOn (fun p : X d × X d =>
        (shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) p.1 p.2).re
          * ‖u p.1 p.2‖ ^ 2) (fundamentalDomain d P)
    ∧ ∀ j : Fin d,
        IntegrableOn (ibpDensity F u j) (fundamentalDomain d P)
        ∧ IntegrableOn (fun p : X d × X d =>
            fderiv ℝ (fun w : X d => ibpDensity F u j (p.1, w)) p.2 (Pi.single j (1 : ℝ)))
            (fundamentalDomain d P)
        ∧ IntegrableOn (fun p : X d × X d =>
            fderiv ℝ (fun y : X d => ibpDensity F u j (y, p.2)) p.1 (Pi.single j (1 : ℝ)))
            (fundamentalDomain d P)

/-! ## Item 33 -- the gate becomes a theorem -/

/-- **Item 33 (`eq:P00-L2-identity`, the integration-by-parts step of `lem:P00-L2`'s proof).**
The `ShiftedDivIBP` gate of `SkewCancellation.lean`, *derived* for a smooth `P`-periodic pair
`(F, u)` satisfying the `L¹` conditions of `ShiftedDivIBPIntegrable`.

Regime: `0 < d`, `0 < P`, every `t`; `F` and `u` jointly `C^∞`, `F` `P`-periodic in every
`z`-coordinate, `u` `P`-periodic in `z` (`ZPeriodicLift`), and the `L¹` conditions of
`ShiftedDivIBPIntegrable` on the fundamental cell `[0,P)^d × ℝ^d`.

Proof: the Leibniz identity `∑_j 𝒟ₜ_j(F_j‖u‖²) = ∑_j F_j (𝒟ₜ_j‖u‖²) + (𝒟ₜ·F)‖u‖²` turns the
two sides of `ShiftedDivIBP` into the single integral `∫ ∑_j 𝒟ₜ_j(F_j‖u‖²)`, which vanishes
direction by direction: the `∇_v` half by `integral_fderiv_eq_zero_of_integrable` at each
fixed `z` (Fubini in the `(z,v)` order), the `∇_z` half by `integral_box_fderiv_z_eq_zero` at
each fixed `v` (Fubini in the `(v,z)` order). -/
theorem shiftedDivIBP_of_integrable (hd : 0 < d) {P t : ℝ} (hP : 0 < P)
    {F : X d → X d → (Fin d → ℝ)} {u : X d → X d → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    (hFper : ∀ (z v : X d) (j i : Fin d), F (z + Pi.single i P) v j = F z v j)
    (huper : ZPeriodicLift P u)
    (hint : ShiftedDivIBPIntegrable P t F u) :
    ShiftedDivIBP P t F u := by
  obtain ⟨hintL, hintR, hintj⟩ := hint
  -- ### Smoothness bookkeeping: components, the weight `‖u‖²`, the density, and their slices
  have hFj : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2 j) :=
    fun j => contDiff_pi.mp hF j
  have hN : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => ‖u p.1 p.2‖ ^ 2) :=
    hu.norm_sq (𝕜 := ℂ)
  have hDens : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (ibpDensity F u j) := fun j => (hFj j).mul hN
  have hsliceV : ∀ {g : X d × X d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ z : X d,
      ContDiff ℝ (⊤ : ℕ∞) (fun w : X d => g (z, w)) := by
    intro g hg z
    exact hg.comp (contDiff_const.prodMk contDiff_id)
  have hsliceZ : ∀ {g : X d × X d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ v : X d,
      ContDiff ℝ (⊤ : ℕ∞) (fun y : X d => g (y, v)) := by
    intro g hg v
    exact hg.comp (contDiff_id.prodMk contDiff_const)
  have hDN_v : ∀ z v : X d, DifferentiableAt ℝ (fun w : X d => ‖u z w‖ ^ 2) v := by
    intro z v; exact ((hsliceV hN z).differentiable (by simp)) v
  have hDN_z : ∀ z v : X d, DifferentiableAt ℝ (fun y : X d => ‖u y v‖ ^ 2) z := by
    intro z v; exact ((hsliceZ hN v).differentiable (by simp)) z
  have hDF_v : ∀ (j : Fin d) (z v : X d), DifferentiableAt ℝ (fun w : X d => F z w j) v := by
    intro j z v; exact ((hsliceV (hFj j) z).differentiable (by simp)) v
  have hDF_z : ∀ (j : Fin d) (z v : X d), DifferentiableAt ℝ (fun y : X d => F y v j) z := by
    intro j z v; exact ((hsliceZ (hFj j) v).differentiable (by simp)) z
  have hDens_v : ∀ (j : Fin d) (z : X d),
      Differentiable ℝ (fun w : X d => ibpDensity F u j (z, w)) := by
    intro j z; exact (hsliceV (hDens j) z).differentiable (by simp)
  have hDens_z : ∀ (j : Fin d) (v : X d),
      ContDiff ℝ 1 (fun y : X d => ibpDensity F u j (y, v)) := by
    intro j v
    exact (hsliceZ (hDens j) v).of_le (by exact_mod_cast le_top)
  -- ### The cell measure as a product, so that Fubini applies in either order
  have hmeas : (((volume : Measure (X d)).restrict (Set.Ico (0 : X d) (fun _ => P))).prod
      (volume : Measure (X d)))
      = (volume : Measure (X d × X d)).restrict (fundamentalDomain d P) := by
    have h1 := Measure.prod_restrict (μ := (volume : Measure (X d)))
      (ν := (volume : Measure (X d))) (Set.Ico (0 : X d) (fun _ => P)) Set.univ
    rw [Measure.restrict_univ] at h1
    exact h1
  -- ### The `∇_v` half: item 31 at each fixed `z`, after Fubini in the `(z,v)` order
  have hDvj : ∀ j : Fin d, (∫ p in fundamentalDomain d P,
      fderiv ℝ (fun w : X d => ibpDensity F u j (p.1, w)) p.2 (Pi.single j (1 : ℝ))) = 0 := by
    intro j
    obtain ⟨hi0, hiv, -⟩ := hintj j
    have hi0' : Integrable (ibpDensity F u j)
        (((volume : Measure (X d)).restrict (Set.Ico (0 : X d) (fun _ => P))).prod volume) := by
      rw [hmeas]; exact hi0
    have hiv' : Integrable (fun p : X d × X d =>
        fderiv ℝ (fun w : X d => ibpDensity F u j (p.1, w)) p.2 (Pi.single j (1 : ℝ)))
        (((volume : Measure (X d)).restrict (Set.Ico (0 : X d) (fun _ => P))).prod volume) := by
      rw [hmeas]; exact hiv
    rw [← hmeas, integral_prod _ hiv']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hi0'.prod_right_ae, hiv'.prod_right_ae] with z h0 hv
    exact integral_fderiv_eq_zero_of_integrable (hDens_v j z) j h0 hv
  -- ### The `∇_z` half: item 32 at each fixed `v`, after Fubini in the `(v,z)` order
  have hDzj : ∀ j : Fin d, (∫ p in fundamentalDomain d P,
      fderiv ℝ (fun y : X d => ibpDensity F u j (y, p.2)) p.1 (Pi.single j (1 : ℝ))) = 0 := by
    intro j
    obtain ⟨-, -, hiz⟩ := hintj j
    have hiz' : Integrable (fun p : X d × X d =>
        fderiv ℝ (fun y : X d => ibpDensity F u j (y, p.2)) p.1 (Pi.single j (1 : ℝ)))
        (((volume : Measure (X d)).restrict (Set.Ico (0 : X d) (fun _ => P))).prod volume) := by
      rw [hmeas]; exact hiz
    rw [← hmeas, integral_prod_symm _ hiz']
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
    refine integral_box_fderiv_z_eq_zero hd hP j (hDens_z j v) (fun z => ?_)
    simp only [ibpDensity_apply]
    rw [hFper z v j j, huper z v j]
  -- ### The pointwise Leibniz identity: both sides of the gate come from one divergence
  have hpt : ∀ p : X d × X d,
      (∑ j : Fin d, F p.1 p.2 j * (shiftedVelocityDeriv t (normSqC u) p.1 p.2 j).re)
        + (shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) p.1 p.2).re
            * ‖u p.1 p.2‖ ^ 2
      = ∑ j : Fin d,
          (fderiv ℝ (fun w : X d => ibpDensity F u j (p.1, w)) p.2 (Pi.single j (1 : ℝ))
            - t * fderiv ℝ (fun y : X d => ibpDensity F u j (y, p.2)) p.1
                (Pi.single j (1 : ℝ))) := by
    intro p
    rw [re_shiftedDivergence_ofReal t (fun j => hDF_v j p.1 p.2) (fun j => hDF_z j p.1 p.2),
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [re_shiftedVelocityDeriv_normSqC t j (hDN_v p.1 p.2) (hDN_z p.1 p.2),
      fderiv_ibpDensity_v j p.1 p.2 (hDF_v j p.1 p.2) (hDN_v p.1 p.2),
      fderiv_ibpDensity_z j p.1 p.2 (hDF_z j p.1 p.2) (hDN_z p.1 p.2)]
    ring
  -- ### Assemble: the combined integral vanishes direction by direction
  have hsplit : ∀ j : Fin d, IntegrableOn (fun p : X d × X d =>
      fderiv ℝ (fun w : X d => ibpDensity F u j (p.1, w)) p.2 (Pi.single j (1 : ℝ))
        - t * fderiv ℝ (fun y : X d => ibpDensity F u j (y, p.2)) p.1 (Pi.single j (1 : ℝ)))
      (fundamentalDomain d P) := by
    intro j
    obtain ⟨-, hiv, hiz⟩ := hintj j
    exact hiv.sub (hiz.const_mul t)
  have hzero : (∫ p in fundamentalDomain d P,
      ((∑ j : Fin d, F p.1 p.2 j * (shiftedVelocityDeriv t (normSqC u) p.1 p.2 j).re)
        + (shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) p.1 p.2).re
            * ‖u p.1 p.2‖ ^ 2)) = 0 := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_finset_sum _ (fun j _ => hsplit j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨-, hiv, hiz⟩ := hintj j
    rw [MeasureTheory.integral_sub hiv (hiz.const_mul t),
      MeasureTheory.integral_const_mul, hDvj j, hDzj j]
    ring
  rw [MeasureTheory.integral_add hintL hintR] at hzero
  unfold ShiftedDivIBP
  linarith

end RegularizedVP

end
