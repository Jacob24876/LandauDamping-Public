import LandauDamping.RegularizedVP.Concrete.Field
import LandauDamping.RegularizedVP.Concrete.Product
import AnalysisBase.MeasureTheory.Function.LpDominatedConvergence

/-!
# Joint continuity of the concrete nonlinearity in the integral `X_*` norm

`ImportedRegularizedEstimates` carries `NL_jointContinuous`, i.e. joint continuity of
`(t, f) ↦ NL_ε(t, f)` **into `X_*`**, which is `prop:P00B-local-lipschitz`'s clause verbatim.
This module supplies the analytic input: the map

    (t, x) ↦ 𝓕_ε[x](t) · g   ∈ X_*

is continuous, for a fixed carrier family `g : Fin d → X_*^{+0}`.

## Why the `t`-direction cannot be taken in the field space

The two earlier bundle fields asserted continuity of `t ↦ 𝓕_ε[f](t)` in `PhaseSupW`, and
`MATH-P16-feps-continuity` records why that is false: `PhaseSupW`'s norm is a supremum over all
`(z, v)`, `𝓕_ε[f](t)(z,v) = E(z + tv)`, and `(z,v) ↦ (z + tv, hv)` is a bijection, so the
`t`-difference has sup norm equal to `osc(E)` for **every** nonzero step. **Nothing below routes
through continuity of the field in `PhaseSupW`.** The `t`-limit is taken only *after* multiplying
by the carrier element and integrating -- i.e. in the `L²` norm, where a fixed spatial oscillation
is weighted by the `L²` mass of the second factor. That is exactly the trade the source makes.

## The route

1. `FepsTotal` extends `FepsConcrete` to all of `ℝ` by precomposing with `Set.projIcc`, which is
   continuous and the identity on `Icc 0 T`. The A1/A2 bounds are restated **for every `t : ℝ`**,
   which is stronger than the landed `t ∈ Icc 0 T` form and is what the domination below needs.
2. For `ε > 0` the field is a **finite** trigonometric polynomial: `fieldCoeff` carries `Pieps ε k`
   as a factor through `densityTrace`/`Jeps`, so it vanishes off the finite set
   `FieldTrace.finite_support_Pieps` names (`field_eq_finsum`).
3. Hence `(t, x) ↦ E_ε(t, x)` is jointly continuous -- each summand is
   `fieldCoeff ε W a t k j · e_k(x)`, continuous in `t` by
   `FieldTrace.continuous_densityTrace_fiber` and in `x` by `FieldTrace.fourierMode_contDiff`.
   Composing with `t ↦ (t, z + t•v)` gives continuity of `t ↦ 𝓕_ε[x](t)(z,v)` at every fixed
   `(z,v)`. **This is the only place the finite mode sum is used**, and it is the pointwise input
   to dominated convergence.
4. The `t`-direction of the product is then dominated convergence in the `L²` norm: the integrand
   is dominated by `(2K‖b_j‖)²` with `K` the A1 bound -- a dominator independent of `t`, which is
   why step 1 restates A1 totally -- and the pointwise limit is `0` by step 3.
5. Joint continuity follows from `ε/2 + ε/2`: the `x`-direction is A2 plus bilinearity and is
   **uniform in `t`**, the `t`-direction is step 4 at the fixed datum `x₀`.

## Regime

`ε > 0` throughout (step 2 needs it), `0 ≤ T` for the `projIcc` extension, and the `W`-symbol
decay hypotheses `hC_W`/`hγW`/`hW`/`hq` of `pullbackField_WNinf_bound`. Nothing here is restricted
to `Icc 0 T`: `FepsTotal` is total in `t` and every statement below is on all of `ℝ`.

## A promoted analytic helper

`tendsto_eLpNorm_two_of_dominated` mentions no Landau-damping object -- it is `L²`-dominated
convergence along a countably generated filter, stated for `ℂ`-valued functions on an arbitrary
measure space. Its proof now lives in `AnalysisBase`; the declaration below preserves this module's
original API for existing consumers.
-/

open MeasureTheory Geometry Filter Topology
open CylinderFourier PeriodicBox PeriodicSynthesis FieldTrace CoordSobolev
open scoped ENNReal NNReal

namespace RegularizedVP

/-! ## Step 1 -- the field functional, total in `t` -/

/-- **The concrete field functional, made total in `t`** by precomposing with the retraction
`Set.projIcc` of `ℝ` onto `Icc 0 T`.

The bundle's `Feps : Xast d M → ℝ → W` field is total while `FepsConcrete` needs
`ht : t ∈ Set.Icc 0 T` (both landed inputs are uniform bounds on a bounded time interval). The
retraction is continuous and the identity on `Icc 0 T` (`FepsTotal_of_mem`), so on the interval
where `eq:reg-profile` is posed this **is** `eq:P00-field-functional`, and off it the value is the
one at the nearer endpoint.

Regime: every `t : ℝ`, `0 ≤ T`, `ε > 0`. -/
noncomputable def FepsTotal (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) (x : Xast d M) (t : ℝ) : PhaseSupW d N :=
  FepsConcrete d M N hε W hC_W hγW hW q hq T physRep x
    ((Set.projIcc (0 : ℝ) T hT t : ℝ)) (Set.projIcc (0 : ℝ) T hT t).2

@[simp] theorem FepsTotal_toFun {d M N : ℕ} {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) (x : Xast d M) (t : ℝ) :
    (FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t).toFun
      = pullbackField ε W (coeffFieldOf (physRep x)) ((Set.projIcc (0 : ℝ) T hT t : ℝ)) := rfl

/-- On `Icc 0 T` the total extension **is** the honest field functional: `Set.projIcc` is the
identity there. -/
theorem FepsTotal_of_mem {d M N : ℕ} {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) (x : Xast d M) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t
      = FepsConcrete d M N hε W hC_W hγW hW q hq T physRep x t ht := by
  have hproj : ((Set.projIcc (0 : ℝ) T hT t : ℝ)) = t := by
    rw [Set.projIcc_of_mem hT ht]
  refine PhaseSupW.ext ?_
  rw [FepsTotal_toFun, FepsConcrete_toFun, hproj]

/-- **A1 for the total extension, on all of `ℝ`.** Stronger than the landed A1: `Set.projIcc`
always lands in `Icc 0 T`, so the uniform field bound holds at *every* real time. That is what the
dominated-convergence step needs, since its dominator must not depend on `t`. -/
theorem FepsTotal_norm_le (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) :
    ∃ C ≥ 0, ∀ (x : Xast d M) (t : ℝ),
      ‖FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t‖ ≤ C * ‖physRep x‖ := by
  obtain ⟨C, hC, hbound⟩ := FepsConcrete_norm_le d M N hε W hC_W hγW hW q hq T physRep
  exact ⟨C, hC, fun x t => hbound x _ (Set.projIcc (0 : ℝ) T hT t).2⟩

/-- **A2 for the total extension, on all of `ℝ`** -- same statement and same reason as
`FepsTotal_norm_le`. -/
theorem FepsTotal_diff_norm_le (d M N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) :
    ∃ C ≥ 0, ∀ (x y : Xast d M) (t : ℝ),
      ‖FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t
          - FepsTotal d M N hε W hC_W hγW hW q hq hT physRep y t‖
        ≤ C * ‖physRep (x - y)‖ := by
  obtain ⟨C, hC, hbound⟩ := FepsConcrete_diff_norm_le d M N hε W hC_W hγW hW q hq T physRep
  exact ⟨C, hC, fun x y t => hbound x y _ (Set.projIcc (0 : ℝ) T hT t).2⟩

/-! ## Step 2 -- for `ε > 0` the mode sum is finite -/

/-- The field coefficient vanishes wherever the mode cutoff does: `Pieps ε k` is a factor of
`Jeps`, hence of `densityTrace`, hence of `fieldCoeff`. Unconditional in `ε`. -/
theorem fieldCoeff_eq_zero_of_Pieps_eq_zero {d : ℕ} (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (k : LatticeVec d) (j : Fin d)
    (h : Pieps ε k = 0) : fieldCoeff ε W a t k j = 0 := by
  rw [fieldCoeff_apply, densityTrace_def, Jeps_apply, h]
  simp

/-- **For `ε > 0` the field is a finite trigonometric polynomial.** The `tsum` of `field` collapses
to a `Finset.sum` over the finite support of the mode cutoff `Pieps ε`.

Regime: `ε > 0` (that is where `finite_support_Pieps` lives); every `t`, `x`, `j`, `W` and `a`.
No measurability or `L²` hypothesis on `a` is needed -- this is an algebraic collapse of the
`tsum`, not a convergence statement. -/
theorem field_eq_finsum {d : ℕ} {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (x : Geometry.X d) (j : Fin d) :
    field ε W a t x j
      = ∑ k ∈ (FieldTrace.finite_support_Pieps (d := d) (ε := ε) hε).toFinset,
          fieldCoeff ε W a t k j * fourierMode k x := by
  rw [field_apply]
  refine tsum_eq_sum ?_
  intro k hk
  have hP : Pieps ε k = 0 := by
    by_contra hne
    exact hk ((Set.Finite.mem_toFinset _).mpr hne)
  rw [fieldCoeff_eq_zero_of_Pieps_eq_zero ε W a t k j hP, zero_mul]

/-! ## Step 3 -- pointwise joint continuity of the field -/

/-- Each field coefficient is continuous in time: `densityTrace` is (landed,
`continuous_densityTrace_fiber`) and the `-i kⱼ Ŵ(k)` prefactor is constant. -/
theorem continuous_fieldCoeff_time {d : ℕ} {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (a k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha : MixedCoeffL2 a) (k : LatticeVec d) (j : Fin d) :
    Continuous (fun t : ℝ => fieldCoeff ε W a t k j) := by
  simp only [fieldCoeff_apply]
  exact continuous_const.mul (continuous_densityTrace_fiber hε a hmeas ha k)

/-- **The field is jointly continuous in `(t, x)`.** A finite sum (step 2) of products of a
`t`-continuous coefficient with an `x`-smooth character.

Regime: `ε > 0`; every `W`, and any coefficient field `a` whose fibres are measurable and
square-summable (the two side conditions `continuous_densityTrace_fiber` takes). -/
theorem continuous_field_uncurry {d : ℕ} {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (a k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha : MixedCoeffL2 a) (j : Fin d) :
    Continuous (fun p : ℝ × Geometry.X d => field ε W a p.1 p.2 j) := by
  have hfin : (fun p : ℝ × Geometry.X d => field ε W a p.1 p.2 j)
      = fun p : ℝ × Geometry.X d =>
          ∑ k ∈ (FieldTrace.finite_support_Pieps (d := d) (ε := ε) hε).toFinset,
            fieldCoeff ε W a p.1 k j * fourierMode k p.2 := by
    funext p
    exact field_eq_finsum hε W a p.1 p.2 j
  rw [hfin]
  refine continuous_finset_sum _ fun k _ => ?_
  exact ((continuous_fieldCoeff_time hε W a hmeas ha k j).comp continuous_fst).mul
    ((FieldTrace.fourierMode_contDiff k).continuous.comp continuous_snd)

/-- **The pullback field is continuous in time at every fixed `(z, v)`.**

This is the honest `t`-continuity statement about `𝓕_ε`: *pointwise* in phase space, never
uniformly in `(z,v)` -- the uniform statement is false (`MATH-P16-feps-continuity`). Both
occurrences of `t` move at once (`𝓕_ε[a](t,z,v) = E_ε(t, z + t•v)`), which is why the joint
continuity of the previous lemma is the thing that has to be proved first. -/
theorem continuous_pullbackField_time {d : ℕ} {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (a k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha : MixedCoeffL2 a) (z v : Geometry.X d) (j : Fin d) :
    Continuous (fun t : ℝ => pullbackField ε W a t z v j) := by
  have h : (fun t : ℝ => pullbackField ε W a t z v j)
      = (fun p : ℝ × Geometry.X d => field ε W a p.1 p.2 j) ∘ fun t : ℝ => (t, z + t • v) := rfl
  rw [h]
  refine (continuous_field_uncurry hε W a hmeas ha j).comp ?_
  exact continuous_id.prodMk (continuous_const.add (continuous_id.smul continuous_const))

/-- The concrete field, read along the measurable section of the `2π`-cover, is continuous in `t`
at every fixed base point. `Set.projIcc` is continuous, so the total extension inherits it. -/
theorem continuous_fieldAlongSection_FepsTotal (d M N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) (x : Xast d M) (j : Fin d) (p : ZV d) :
    Continuous (fun t : ℝ =>
      fieldAlongSection d N
        (FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t) j p) := by
  have h1 : Continuous (fun s : ℝ =>
      pullbackField ε W (coeffFieldOf (physRep x)) s
        (boxSection d p).1 (boxSection d p).2 j) :=
    continuous_pullbackField_time hε W (coeffFieldOf (physRep x))
      (aestronglyMeasurable_coeffFieldOf_physRep physRep x)
      (mixedCoeffL2_coeffFieldOf_physRep physRep x) _ _ j
  have h2 : Continuous (fun t : ℝ => ((Set.projIcc (0 : ℝ) T hT t : ℝ))) :=
    continuous_subtype_val.comp (continuous_projIcc (h := hT))
  exact h1.comp h2

/-! ## Step 4 -- the `t`-direction of the product, by dominated convergence -/

/-- **`L²`-dominated convergence along `𝓝 t₀`.** This compatibility wrapper delegates to the
corresponding generic theorem promoted to `AnalysisBase`. -/
theorem tendsto_eLpNorm_two_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : ℝ → α → ℂ) (t₀ : ℝ) (hmeas : ∀ t : ℝ, AEMeasurable (u t) μ)
    (b : α → ℝ≥0∞) (hb : ∫⁻ p, b p ^ (2 : ℝ) ∂ μ ≠ ⊤)
    (hdom : ∀ (t : ℝ) (p : α), ‖u t p‖ₑ ≤ b p)
    (hlim : ∀ p : α, Tendsto (fun t : ℝ => u t p) (nhds t₀) (nhds 0)) :
    Tendsto (fun t : ℝ => (eLpNorm (u t) 2 μ).toReal) (nhds t₀) (nhds 0) := by
  exact MeasureTheory.tendsto_eLpNorm_two_of_dominated u t₀ hmeas b hb hdom hlim
/-- The `X_*` distance between two one-term products with the same carrier factor is the `L²`
seminorm of the pointwise difference of the field factors times that carrier element. Pure
bookkeeping: `Lp.norm_def` plus the two `MemLp.coeFn_toLp`s. -/
theorem norm_prodLowTerm_sub_eq_eLpNorm {d M N : ℕ} (a a' : PhaseSupW d N) (j : Fin d)
    (bj : Lp ℂ 2 (muXast d (M + 0))) :
    ‖prodLowTerm d M N a j bj - prodLowTerm d M N a' j bj‖
      = (eLpNorm (fun p : ZV d =>
            (fieldAlongSection d N a j p - fieldAlongSection d N a' j p)
              * (bj : ZV d → ℂ) p) 2 (muXast d M)).toReal := by
  have hae : ((prodLowTerm d M N a j bj - prodLowTerm d M N a' j bj : Lp ℂ 2 (muXast d M)) :
        ZV d → ℂ)
      =ᵐ[muXast d M] fun p : ZV d =>
        (fieldAlongSection d N a j p - fieldAlongSection d N a' j p) * (bj : ZV d → ℂ) p := by
    filter_upwards [Lp.coeFn_sub (prodLowTerm d M N a j bj) (prodLowTerm d M N a' j bj),
      coeFn_prodLowTerm (M := M) (N := N) a j bj,
      coeFn_prodLowTerm (M := M) (N := N) a' j bj] with p h1 h2 h3
    simp only [h1, Pi.sub_apply, h2, h3]
    ring
  rw [Lp.norm_def, eLpNorm_congr_ae hae]

/-- **The dominated-convergence core.** For a family of field elements that is *uniformly bounded*
in the `W^{N,∞}` norm and *pointwise* continuous in `t` along the section, the one-term product is
continuous in `t` in the **integral** `X_*` norm.

The dominator is `2K‖b_j‖`, independent of `t` -- this is where the uniform bound `hK` is spent;
the pointwise limit is `0` by `hcont`. **No continuity of `t ↦ F t` in `PhaseSupW` is assumed or
used**, which is the whole point (`MATH-P16-feps-continuity`).

Regime: every `t₀ : ℝ`, every `K` dominating the family, every `j` and `b_j ∈ X_*^{+0}`. -/
theorem tendsto_prodLowTerm_of_pointwise (d M N : ℕ) (F : ℝ → PhaseSupW d N) {K : ℝ}
    (hK : ∀ t : ℝ, ‖F t‖ ≤ K) (j : Fin d) (bj : Lp ℂ 2 (muXast d (M + 0))) (t₀ : ℝ)
    (hcont : ∀ p : ZV d, Continuous (fun t : ℝ => fieldAlongSection d N (F t) j p)) :
    Tendsto (fun t : ℝ =>
        ‖prodLowTerm d M N (F t) j bj - prodLowTerm d M N (F t₀) j bj‖) (nhds t₀) (nhds 0) := by
  have hbjmeas : AEMeasurable ((bj : ZV d → ℂ)) (muXast d M) :=
    (Lp.aestronglyMeasurable bj).aemeasurable
  have hbjfin : ∫⁻ p, ‖(bj : ZV d → ℂ) p‖ₑ ^ (2 : ℝ) ∂ (muXast d M) ≠ ⊤ := by
    have hlt : eLpNorm ((bj : ZV d → ℂ)) 2 (muXast d M) < ⊤ := Lp.eLpNorm_lt_top bj
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (μ := muXast d M) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hlt
    simp only [ENNReal.toReal_ofNat] at h
    exact h.ne
  have hcnn : ENNReal.ofReal (2 * K) ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  simp only [norm_prodLowTerm_sub_eq_eLpNorm]
  refine tendsto_eLpNorm_two_of_dominated
    (fun t p => (fieldAlongSection d N (F t) j p - fieldAlongSection d N (F t₀) j p)
      * (bj : ZV d → ℂ) p)
    t₀ ?_ (fun p => ENNReal.ofReal (2 * K) * ‖(bj : ZV d → ℂ) p‖ₑ) ?_ ?_ ?_
  · intro t
    exact (((measurable_fieldAlongSection (F t) j).sub
      (measurable_fieldAlongSection (F t₀) j)).aemeasurable).mul hbjmeas
  · have hsplit : ∀ p : ZV d,
        (ENNReal.ofReal (2 * K) * ‖(bj : ZV d → ℂ) p‖ₑ) ^ (2 : ℝ)
          = ENNReal.ofReal (2 * K) ^ (2 : ℝ) * ‖(bj : ZV d → ℂ) p‖ₑ ^ (2 : ℝ) := fun p =>
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    simp only [hsplit]
    rw [lintegral_const_mul' _ _ hcnn]
    exact ENNReal.mul_ne_top hcnn hbjfin
  · intro t p
    have h1 : ‖fieldAlongSection d N (F t) j p - fieldAlongSection d N (F t₀) j p‖ ≤ 2 * K := by
      have hsub := norm_sub_le (fieldAlongSection d N (F t) j p)
        (fieldAlongSection d N (F t₀) j p)
      have h2 := (norm_fieldAlongSection_le (F t) j p).trans (hK t)
      have h3 := (norm_fieldAlongSection_le (F t₀) j p).trans (hK t₀)
      linarith
    have hle : ‖fieldAlongSection d N (F t) j p - fieldAlongSection d N (F t₀) j p‖ₑ
        ≤ ENNReal.ofReal (2 * K) := by
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal h1
    rw [enorm_mul]
    exact mul_le_mul' hle le_rfl
  · intro p
    have h1 : Tendsto (fun t : ℝ => fieldAlongSection d N (F t) j p) (nhds t₀)
        (nhds (fieldAlongSection d N (F t₀) j p)) := (hcont p).tendsto t₀
    have h2 : Tendsto (fun t : ℝ =>
        fieldAlongSection d N (F t) j p - fieldAlongSection d N (F t₀) j p) (nhds t₀)
        (nhds 0) := by
      simpa using h1.sub (tendsto_const_nhds
        (x := fieldAlongSection d N (F t₀) j p) (f := nhds t₀))
    simpa using h2.mul (tendsto_const_nhds (x := (bj : ZV d → ℂ) p) (f := nhds t₀))

/-- The full `d`-term contraction inherits the `t`-continuity of its terms, by `norm_sum_le`. -/
theorem tendsto_prodLowConcrete_of_pointwise (d M N : ℕ) (F : ℝ → PhaseSupW d N) {K : ℝ}
    (hK : ∀ t : ℝ, ‖F t‖ ≤ K) (g : Fin d → Lp ℂ 2 (muXast d (M + 0))) (t₀ : ℝ)
    (hcont : ∀ (j : Fin d) (p : ZV d),
      Continuous (fun t : ℝ => fieldAlongSection d N (F t) j p)) :
    Tendsto (fun t : ℝ =>
        ‖prodLowConcrete d M N (F t) g - prodLowConcrete d M N (F t₀) g‖) (nhds t₀) (nhds 0) := by
  have hsum : Tendsto (fun t : ℝ => ∑ j : Fin d,
      ‖prodLowTerm d M N (F t) j (g j) - prodLowTerm d M N (F t₀) j (g j)‖)
      (nhds t₀) (nhds 0) := by
    have h := tendsto_finset_sum (Finset.univ : Finset (Fin d))
      (fun j _ => tendsto_prodLowTerm_of_pointwise d M N F hK j (g j) t₀ (hcont j))
    simpa using h
  refine squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _)
    (Filter.Eventually.of_forall fun t => ?_) hsum
  rw [prodLowConcrete_def, prodLowConcrete_def, ← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

/-! ## Step 5 -- joint continuity -/

/-- The tame product is additive in the field slot, hence subtractive. -/
theorem prodLowConcrete_sub_left {d M N : ℕ} (a₁ a₂ : PhaseSupW d N)
    (b : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    prodLowConcrete d M N (a₁ - a₂) b
      = prodLowConcrete d M N a₁ b - prodLowConcrete d M N a₂ b := by
  have hadd : a₁ - a₂ + a₂ = a₁ := sub_add_cancel a₁ a₂
  have h := prodLowConcrete_add_left (M := M) (a₁ - a₂) a₂ b
  rw [hadd] at h
  exact eq_sub_of_add_eq h.symm

/-- **Joint continuity of `(t, x) ↦ 𝓕(x, t) · g`, from A1, A2 and pointwise `t`-continuity.**

The abstract form of step 5, so that the concrete instance is a one-line application. The two
directions are taken differently and that asymmetry is the mathematics:
* in `x`, A2 plus bilinearity give a bound **uniform in `t`** --
  `‖Ψ(t,x) − Ψ(t,y)‖ ≤ d·C₂·‖L‖·‖g‖·‖x − y‖`;
* in `t`, at the *fixed* datum `x₀`, dominated convergence in `L²`
  (`tendsto_prodLowConcrete_of_pointwise`), for which A1 supplies the `t`-independent dominator.

Note that `hA1` is used only through the constant `C₁ * ‖L x₀‖`, i.e. only as a bound uniform in
`t` at a fixed datum; no bound uniform in `x` is needed or available. -/
theorem continuous_prodLowConcrete_of_estimates (d M N : ℕ)
    (FF : Xast d M → ℝ → PhaseSupW d N) {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (L : Xast d M →L[ℂ] H_phys d)
    (hA1 : ∀ (x : Xast d M) (t : ℝ), ‖FF x t‖ ≤ C₁ * ‖L x‖)
    (hA2 : ∀ (x y : Xast d M) (t : ℝ), ‖FF x t - FF y t‖ ≤ C₂ * ‖L (x - y)‖)
    (hcont : ∀ (x : Xast d M) (j : Fin d) (p : ZV d),
      Continuous (fun t : ℝ => fieldAlongSection d N (FF x t) j p))
    (g : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    Continuous (Function.uncurry fun (t : ℝ) (x : Xast d M) =>
      prodLowConcrete d M N (FF x t) g) := by
  -- the `x`-direction, uniform in `t`
  have hxdir : ∀ (t : ℝ) (x y : Xast d M),
      ‖prodLowConcrete d M N (FF x t) g - prodLowConcrete d M N (FF y t) g‖
        ≤ (d : ℝ) * C₂ * ‖L‖ * ‖g‖ * ‖x - y‖ := by
    intro t x y
    have hsub : prodLowConcrete d M N (FF x t) g - prodLowConcrete d M N (FF y t) g
        = prodLowConcrete d M N (FF x t - FF y t) g :=
      (prodLowConcrete_sub_left (FF x t) (FF y t) g).symm
    have h1 : ‖prodLowConcrete d M N (FF x t - FF y t) g‖
        ≤ (d : ℝ) * ‖FF x t - FF y t‖ * ‖g‖ := norm_prodLowConcrete_le _ _
    have h2 : ‖FF x t - FF y t‖ ≤ C₂ * (‖L‖ * ‖x - y‖) :=
      (hA2 x y t).trans (mul_le_mul_of_nonneg_left (L.le_opNorm _) hC₂)
    have h3 : (d : ℝ) * ‖FF x t - FF y t‖ * ‖g‖
        ≤ (d : ℝ) * (C₂ * (‖L‖ * ‖x - y‖)) * ‖g‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)) (norm_nonneg g)
    rw [hsub]
    calc ‖prodLowConcrete d M N (FF x t - FF y t) g‖
        ≤ (d : ℝ) * ‖FF x t - FF y t‖ * ‖g‖ := h1
      _ ≤ (d : ℝ) * (C₂ * (‖L‖ * ‖x - y‖)) * ‖g‖ := h3
      _ = (d : ℝ) * C₂ * ‖L‖ * ‖g‖ * ‖x - y‖ := by ring
  -- assemble at each point
  have key : Continuous (fun p : ℝ × Xast d M =>
      prodLowConcrete d M N (FF p.2 p.1) g) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    -- the `t`-direction, at the fixed datum `x₀`
    have hB : Tendsto (fun t : ℝ => ‖prodLowConcrete d M N (FF x₀ t) g
        - prodLowConcrete d M N (FF x₀ t₀) g‖) (nhds t₀) (nhds 0) :=
      tendsto_prodLowConcrete_of_pointwise d M N (fun t => FF x₀ t)
        (K := C₁ * ‖L x₀‖) (fun t => hA1 x₀ t) g t₀ (fun j p => hcont x₀ j p)
    have hB' : Tendsto (fun p : ℝ × Xast d M => ‖prodLowConcrete d M N (FF x₀ p.1) g
        - prodLowConcrete d M N (FF x₀ t₀) g‖) (nhds (t₀, x₀)) (nhds 0) :=
      hB.comp (continuous_fst.tendsto ((t₀, x₀) : ℝ × Xast d M))
    -- the `x`-direction
    have h2 : Tendsto (fun p : ℝ × Xast d M => p.2) (nhds (t₀, x₀)) (nhds x₀) :=
      continuous_snd.tendsto _
    have h1 : Tendsto (fun p : ℝ × Xast d M => p.2 - x₀) (nhds (t₀, x₀)) (nhds 0) := by
      have h := h2.sub (tendsto_const_nhds (x := x₀) (f := nhds ((t₀, x₀) : ℝ × Xast d M)))
      rwa [sub_self] at h
    have hx : Tendsto (fun p : ℝ × Xast d M => ‖p.2 - x₀‖) (nhds (t₀, x₀)) (nhds 0) := by
      have h := h1.norm
      rwa [norm_zero] at h
    have hA : Tendsto (fun p : ℝ × Xast d M =>
        (d : ℝ) * C₂ * ‖L‖ * ‖g‖ * ‖p.2 - x₀‖) (nhds (t₀, x₀)) (nhds 0) := by
      have h := hx.const_mul ((d : ℝ) * C₂ * ‖L‖ * ‖g‖)
      rwa [mul_zero] at h
    have hlim : Tendsto (fun p : ℝ × Xast d M =>
        (d : ℝ) * C₂ * ‖L‖ * ‖g‖ * ‖p.2 - x₀‖
          + ‖prodLowConcrete d M N (FF x₀ p.1) g
              - prodLowConcrete d M N (FF x₀ t₀) g‖) (nhds (t₀, x₀)) (nhds 0) := by
      -- `rw [add_zero]` would match the `M + 0` in `g`'s type first; pin the equation.
      have hz : ((0 : ℝ) + 0) = 0 := add_zero 0
      have h := hA.add hB'
      rwa [hz] at h
    -- the triangle inequality, pointwise
    have hbd : ∀ p : ℝ × Xast d M,
        ‖prodLowConcrete d M N (FF p.2 p.1) g - prodLowConcrete d M N (FF x₀ t₀) g‖
          ≤ (d : ℝ) * C₂ * ‖L‖ * ‖g‖ * ‖p.2 - x₀‖
            + ‖prodLowConcrete d M N (FF x₀ p.1) g
                - prodLowConcrete d M N (FF x₀ t₀) g‖ := by
      intro p
      have htri : ‖prodLowConcrete d M N (FF p.2 p.1) g - prodLowConcrete d M N (FF x₀ t₀) g‖
          ≤ ‖prodLowConcrete d M N (FF p.2 p.1) g - prodLowConcrete d M N (FF x₀ p.1) g‖
            + ‖prodLowConcrete d M N (FF x₀ p.1) g
                - prodLowConcrete d M N (FF x₀ t₀) g‖ := by
        have h := norm_add_le
          (prodLowConcrete d M N (FF p.2 p.1) g - prodLowConcrete d M N (FF x₀ p.1) g)
          (prodLowConcrete d M N (FF x₀ p.1) g - prodLowConcrete d M N (FF x₀ t₀) g)
        rw [sub_add_sub_cancel] at h
        exact h
      have hxb := hxdir p.1 p.2 x₀
      linarith
    have hnn : ∀ p : ℝ × Xast d M,
        0 ≤ ‖prodLowConcrete d M N (FF p.2 p.1) g
              - prodLowConcrete d M N (FF x₀ t₀) g‖ := fun p => norm_nonneg _
    have hclaim : Tendsto (fun p : ℝ × Xast d M => prodLowConcrete d M N (FF p.2 p.1) g)
        (nhds (t₀, x₀)) (nhds (prodLowConcrete d M N (FF x₀ t₀) g)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      exact squeeze_zero' (Filter.Eventually.of_forall hnn)
        (Filter.Eventually.of_forall hbd) hlim
    exact hclaim
  exact key

/-- **Joint continuity of `(t, x) ↦ 𝓕_ε[x](t) · g` in the integral `X_*` norm.**

This is the analytic content of the bundle's `NL_jointContinuous` field, and it is the source's
clause (`prop:P00B-local-lipschitz`) rather than the false `PhaseSupW`-norm statement the two
retired fields asserted.

Regime: `ε > 0`, `0 ≤ T`, every `g`, and all of `ℝ × Xast d M` -- no restriction to `Icc 0 T`,
because `FepsTotal` is total in `t`. -/
theorem continuous_prodLowConcrete_FepsTotal (d M N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (physRep : Xast d M →L[ℂ] H_phys d) (g : Fin d → Lp ℂ 2 (muXast d (M + 0))) :
    Continuous (Function.uncurry fun (t : ℝ) (x : Xast d M) =>
      prodLowConcrete d M N (FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t) g) := by
  obtain ⟨C₁, _hC₁, hA1⟩ := FepsTotal_norm_le d M N hε W hC_W hγW hW q hq hT physRep
  obtain ⟨C₂, hC₂, hA2⟩ := FepsTotal_diff_norm_le d M N hε W hC_W hγW hW q hq hT physRep
  exact continuous_prodLowConcrete_of_estimates d M N
    (fun x t => FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x t)
    (C₁ := C₁) hC₂ physRep hA1 hA2
    (fun x j p =>
      continuous_fieldAlongSection_FepsTotal d M N hε W hC_W hγW hW q hq hT physRep x j p) g

end RegularizedVP
