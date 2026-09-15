import LandauDamping.RegularizedVP.Concrete.Smoothing
import LandauDamping.RegularizedVP.Concrete.ContinuityQuadratic
import LandauDamping.RegularizedVP.Concrete.Assemble

/-!
# The quadratic instance at budget `M = 0`

`P16a` landed `linearizedBundle`, a term of `ass:P00B-imported-estimates` with `S_ε := 0`, hence
with the **linear** part of `eq:reg-profile` as its vector field. This module lands the
`S_ε ≠ 0` companion: a term whose transport term `L₂ = −S_ε(𝓕_ε·𝒟ₜ S_ε f)` is the honest one,
built on the smoothing operator of `Concrete/Smoothing.lean`.

Two narrowings, both disclosed here and on the module page, and neither of them discovered
mid-proof — each is forced by something measured.

## Narrowing 1: budget `M = 0`

`Concrete/Smoothing.lean` builds `S_ε` only at `M = 0`. That is register entry
`MATH-P16-smoothing-xast`: at `M ≥ 1` the carrier's polynomial velocity weight makes
`‖v^α S_ε x‖ ≲ ∑_{β≤α}‖v^β x‖` the content of A3, and both routes to it need a velocity-fibre
bridge that exists in neither repository nor in Mathlib. At `M = 0` the weight is `P_0 ≡ 1`, the
carrier **is** the unweighted mixed `L²`, and `S_ε` is a bounded Fourier multiplier there.

## Narrowing 2: the physical recovery is the inclusion, not `m(D)⁻¹`

Both bundles take `physRep := physicalOf`, and `physicalOf` is the plain inclusion of a.e.
classes `A₀ : L²(P_M·μ) ↪ L²(μ)` (blueprint item 12, branch **P-A**). It was briefly the inverse
Gevrey multiplier `m(D)⁻¹` — branch (P-B), landed 2026-08-21 and reverted the same day — and the
reason for the reversal is a fact about the landed interface that this module is where it bites.

`L2SkewBridgeData`'s two intertwining fields ask for

    descend u = S_ε (physRep (f t))                                        (hf_rep)
    physRep (L₂(t, f t)) = S_ε (descend (𝓕 · 𝒟ₜ u))                        (hL2_eq)

and `L₂(t, f t) = −S_ε(𝓕 · 𝒟ₜ S_ε (f t))` is built from the **carrier** element, while `hf_rep`
pins `u` to the lift of `S_ε (physRep (f t))`. Being a Fourier multiplier, `m(D)⁻¹` commutes with
`S_ε` and with `𝒟ₜ` — but **not** with multiplication by the field `𝓕`, which is a function of
`(z,v)`. The two sides then differ by the commutator `[m(D)⁻¹, 𝓕·]`, and no choice of `F` repairs
it (`F` is pinned smooth, real and shifted-divergence-free by `hF_smooth`/`hdivfree`); routing
the freedom through `descend` instead moves the same obstruction into `htransport`, which —
because `hdivfree` makes the lift integral vanish — then demands
`re ⟪S_ε m(D)⁻¹ f, m(D)⁻¹(𝓕 · 𝒟ₜ S_ε f)⟫ = 0`, and that is **not** the skew cancellation. The
structure is inhabited at `P16a`'s bundle only because `S_ε = 0` makes both equations `0 = 0`,
which is why the mismatch was never exercised there.

The bundle is coherent when `physRep` is an **isometric identification**, and the inclusion is
one at `M = 0`: `muXast d 0 = muPhys d` and `𝒜 = {0}`, so `norm_physicalOf_zero` is an equality
and `physicalOf_zero_eq_xastZeroIso` identifies the recovery with the carrier ↔ physical
identification that `Concrete/Smoothing.lean` builds `S_ε` through. What it costs is that the
Gevrey recovery is **absent** from this development: `r` and `s` are still fields of the bundle
and are genuinely unused. That is a real narrowing — recorded as `DEC-7`, reopened — and it is
the reason this module does not claim to instantiate the source's `X_*` at its intended
parameters. Nothing downstream needs `m(D)⁻¹`: the project's Gevrey-regularity propagation lives
entirely in `Gevrey/**`, which never mentions `Xast`.

## What `Dt` is, exactly

`RegularizedOperators.Dt` is typed `ℝ → X_*^{+m} → (Fin d → X_*^{+m})` — a bare function on the
whole carrier — while the honest `𝒟ₜ = ∇_v − t∇_z` is unbounded there (that is `P16a` gate `G1`,
register `DEC-P16-dt-bounded`, and it is why A3 bundles `S_ε` and `𝒟ₜ S_ε` jointly). What is
bounded is the **composite** `𝒟ₜ S_ε`, which `Concrete/Smoothing.lean` supplies as `DtSepsXast`.

`dtZero` therefore defines `Dt t g` by transporting `DtSepsXast` along the *preimage* of `g` under
`S_ε`, and `0` off the range. On the range of `S_ε` — which per `RegularizedVP/Field.lean`'s own
docstring is **the only place `Dt` is ever evaluated** in the whole development — this is exactly
`∇_v g − t ∇_z g`, certified by `srcRealizes_dtZero`. Off the range it is `0`, a definitional
choice no theorem inspects. It is well defined because `SepsXast` is **injective**
(`SepsXast_injective`): its symbol `σ_ε` is strictly positive, so the multiplier is injective on
the nose rather than merely dense-ranged.
-/

/-! ### Elaboration note: the graded-degree-zero instances, again

Everything here lives at budget `M = 0`, so the carrier type is *syntactically* `↥(Xast d 0)` --
an `AddSubgroup`-coercion applied at index `0` -- which is the pattern `SetLike.GradeZero.inst*`
is keyed on. Every `SMul ℂ`/`Module ℂ`/`Norm`/`ZeroHomClass` synthesis on it then opens the
~100-candidate search `SetLike ?σ (ZV d →ₘ[μ] ℂ)` with an unknown first argument and blows the
default `synthInstance.maxHeartbeats`. `Concrete/Smoothing.lean` measured this and records the
full diagnosis; the erasure does **not** propagate to importers (Lean does not export attribute
removal), so this module has to repeat it. Raising `synthInstance.maxHeartbeats` also works and
costs about ten seconds per declaration, which is why it is not what is done here. -/

attribute [-instance] SetLike.GradeZero.instMonoid
attribute [-instance] SetLike.GradeZero.instCommMonoid
attribute [-instance] SetLike.GradeZero.instSemiring
attribute [-instance] SetLike.GradeZero.instCommSemiring
attribute [-instance] SetLike.GradeZero.instRing
attribute [-instance] SetLike.GradeZero.instCommRing
attribute [-instance] SetLike.GradeZero.instAlgebra

open MeasureTheory Filter Topology
open CylinderFourier PeriodicBox FieldTrace

namespace RegularizedVP

open LandauDamping

/-! ## `M = 0`: the graph operator is an isometry -/

/-- **At `M = 0` the graph operator `A₀` is norm-preserving.**

`eq:P00B-Xast-norm` reads `‖x‖²_{X_*} = ∑_{α ∈ 𝒜} ‖A_α x‖²`, and at `M = 0` the index set `𝒜` is
the singleton `{0}` (`Aindex_zero`), so the sum has one term. Together with `norm_Aalpha_le` this
pins `A₀` as an isometry at this budget — the reverse inequality, which is false at every `M ≥ 1`
because the weight then genuinely dominates.

This is what makes an **isometric** `physRep` compatible with the bundle's `physRep_dominated`
field; see the module docstring for why the quadratic instance needs one. -/
theorem norm_Aalpha_zero_eq (d : ℕ) (x : Xast d 0) : ‖Aalpha d 0 0 x‖ = ‖x‖ := by
  have hsq : ‖Aalpha d 0 0 x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := norm_sq_eq_sum_norm_Aalpha_sq d 0 x
    rw [Aindex_zero, Finset.sum_singleton] at h
    exact h.symm
  have h0 : (0 : ℝ) ≤ ‖Aalpha d 0 0 x‖ := norm_nonneg _
  have h1 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg _
  nlinarith [hsq, h0, h1]

/-! ## The physical recovery at `M = 0`: the inclusion **is** an isometry

`physicalOf` (`Concrete/Recovery.lean`) is the plain inclusion `A₀ : L²(P_M·μ) ↪ L²(μ)` —
blueprint item 12, branch **P-A**. At budget `M = 0` the velocity weight is `P_0 ≡ 1`, so that
inclusion is norm-preserving, and it coincides with the carrier ↔ physical identification
`xastZeroIso` that `Concrete/Smoothing.lean` builds `S_ε` through. Both facts are what make the
skew bridge of `Concrete/SkewBridge.lean` coherent; see *Narrowing 2* in the module docstring. -/

/-- **The recovery is an isometry at `M = 0`**, not merely a contraction. -/
theorem norm_physicalOf_zero (d : ℕ) (x : Xast d 0) : ‖physicalOf d 0 x‖ = ‖x‖ :=
  norm_Aalpha_zero_eq d x

/-- Both inequalities of `eq:P00B-base-domination` collapse to equalities at `M = 0`: the left one
because the recovery *is* `A₀`, the right one by `norm_Aalpha_zero_eq`. -/
theorem physicalOf_zero_two_sided (d : ℕ) (x : Xast d 0) :
    ‖physicalOf d 0 x‖ = ‖Aalpha d 0 0 x‖ ∧ ‖Aalpha d 0 0 x‖ = ‖x‖ :=
  ⟨rfl, norm_Aalpha_zero_eq d x⟩

/-- **The recovery is the `M = 0` carrier ↔ physical identification.** Both maps send `x` to the
a.e. class of its own representative against `μ_0 = μ_phys`; `A₀` multiplies by `v⁰ = 1` on the
way. This is the equation that transports `Concrete/Smoothing.lean`'s intertwining lemmas — all
stated through `xastZeroIso` — to the bundle's `physRep`. -/
theorem physicalOf_zero_eq_xastZeroIso (d : ℕ) (x : Xast d 0) :
    physicalOf d 0 x = xastZeroIso d x := by
  refine Lp_ext_of_coeFn ?_
  filter_upwards [Aalpha_coeFn d 0 (zero_mem_Aindex d 0) x, coeFn_xastZeroIso d x]
    with p h1 h2
  rw [physicalOf_apply, h1, h2, vMonomial_zero]
  simp

/-- **`S_ε` intertwines the recovery with its physical avatar**: `A₀ ∘ S_ε = S_ε^{phys} ∘ A₀`.
Immediate from `xastZeroIso_SepsXast` once the recovery is identified with `xastZeroIso`, and
**false** for the inverse Gevrey multiplier composed with `A₀` only in the sense that there the
whole bridge fails elsewhere; see the module docstring. -/
theorem physicalOf_zero_SepsXast (d : ℕ) (ε : ℝ) (x : Xast d 0) :
    physicalOf d 0 (SepsXast d ε x) = SepsPhysCLM d ε (physicalOf d 0 x) := by
  have h1 : physicalOf d 0 (SepsXast d ε x) = xastZeroIso d (SepsXast d ε x) :=
    physicalOf_zero_eq_xastZeroIso d (SepsXast d ε x)
  have h2 : physicalOf d 0 x = xastZeroIso d x := physicalOf_zero_eq_xastZeroIso d x
  rw [h1, h2, xastZeroIso_SepsXast]

/-! ## `S_ε` is injective

The one fact about `S_ε` that `Concrete/Smoothing.lean` does not need and this module does: the
Gaussian symbol never vanishes, so the multiplier is injective. This is what makes `Dt` below
well defined on the range of `S_ε`. -/

/-- An `Lp` class is determined by its a.e. representative -- the general form of
`Carrier/Graph.lean`'s `Lp_ext_of_coeFn`, which is stated only over `ZV d`. -/
theorem Lp_two_ext_of_coeFn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a b : Lp ℂ 2 ν} (h : (a : α → ℂ) =ᵐ[ν] (b : α → ℂ)) : a = b := by
  rw [← Lp.toLp_coeFn a (Lp.memLp a), ← Lp.toLp_coeFn b (Lp.memLp b)]
  exact MemLp.toLp_congr _ _ h

/-- The dilated regularizer symbol never vanishes: `σ_ε > 0` pointwise
(`FieldTrace.sepsSymbol_pos`), and a positive real is a nonzero complex. -/
theorem sepsDilSymbol_ne_zero (d : ℕ) (ε : ℝ) (p : CoeffIndex d d) :
    sepsDilSymbol d ε p ≠ 0 := by
  have h : sepsDilSymbol d ε p
      = ((FieldTrace.sepsSymbol ε p.1 ((2 * Real.pi) • p.2) : ℝ) : ℂ) := rfl
  rw [h]
  exact Complex.ofReal_ne_zero.mpr
    (ne_of_gt (FieldTrace.sepsSymbol_pos ε p.1 ((2 * Real.pi) • p.2)))

/-- **`S_ε` is injective on the physical space.** A Fourier multiplier whose symbol is nowhere
zero is injective: `Fcyl` is an isometric equivalence, the multiplier acts by pointwise
multiplication on coefficients (`realizes_multiplierCLM`), and a nonvanishing factor cancels. -/
theorem SepsPhysCLM_injective (d : ℕ) (ε : ℝ) :
    Function.Injective (SepsPhysCLM d ε) := by
  intro F G hFG
  have hF : (Fcyl d d (SepsPhysCLM d ε F) : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d]
        fun p => sepsDilSymbol d ε p * (Fcyl d d F : CoeffIndex d d → ℂ) p :=
    realizes_multiplierCLM (sepsDilSymbol d ε) (aestronglyMeasurable_sepsDilSymbol d ε)
      (norm_sepsDilSymbol_le_one d ε) F
  have hG : (Fcyl d d (SepsPhysCLM d ε G) : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d]
        fun p => sepsDilSymbol d ε p * (Fcyl d d G : CoeffIndex d d → ℂ) p :=
    realizes_multiplierCLM (sepsDilSymbol d ε) (aestronglyMeasurable_sepsDilSymbol d ε)
      (norm_sepsDilSymbol_le_one d ε) G
  rw [hFG] at hF
  -- Cancel the nonvanishing symbol a.e.
  have hcoeff : (Fcyl d d F : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d]
      (Fcyl d d G : CoeffIndex d d → ℂ) := by
    filter_upwards [hF, hG] with p h1 h2
    exact mul_left_cancel₀ (sepsDilSymbol_ne_zero d ε p) (h1.symm.trans h2)
  exact (Fcyl d d).injective (Lp_two_ext_of_coeFn hcoeff)

/-- **`SepsXast` is injective on the carrier at `M = 0`**, transported from
`SepsPhysCLM_injective` through the isometry. -/
theorem SepsXast_injective (d : ℕ) (ε : ℝ) : Function.Injective (SepsXast d ε) := by
  intro x y hxy
  have h : SepsPhysCLM d ε (xastZeroIso d x) = SepsPhysCLM d ε (xastZeroIso d y) := by
    rw [← xastZeroIso_SepsXast, ← xastZeroIso_SepsXast, hxy]
  exact (xastZeroIso d).injective (SepsPhysCLM_injective d ε h)

/-- `S_ε` annihilates only `0`. The usable form of `SepsXast_injective`. -/
theorem SepsXast_eq_zero_iff (d : ℕ) (ε : ℝ) (x : Xast d 0) :
    SepsXast d ε x = 0 ↔ x = 0 := by
  have h0 : SepsXast d ε 0 = 0 := map_zero _
  refine ⟨fun h => SepsXast_injective d ε (h.trans h0.symm), fun h => ?_⟩
  rw [h]; exact h0

/-! ## `Dt` -- the shifted gradient, where the development evaluates it -/

open Classical in
/-- **The bundle's `Dt` field at `M = 0`**: `𝒟ₜ` on the range of `S_ε`, and `0` off it.

`RegularizedOperators.Dt` is a bare function on the whole carrier, while `𝒟ₜ = ∇_v − t∇_z` is
unbounded there (`DEC-P16-dt-bounded`). What *is* bounded is the composite `𝒟ₜ S_ε`, so this
transports `DtSepsXast` along the preimage under `S_ε`, which is well defined by
`SepsXast_injective`. Per `RegularizedVP/Field.lean`'s own docstring the range of `S_ε` is the
only place `Dt` is ever evaluated in the development, and `dtZero_SepsXast` is the equation that
says so. -/
noncomputable def dtZero (d : ℕ) (ε : ℝ) (hε : 0 < ε) (t : ℝ) (g : Xast d (0 + 0)) :
    Fin d → Xast d (0 + 0) :=
  if h : ∃ x, SepsXast d ε x = g then DtSepsXast d ε hε t h.choose else 0

/-- **`Dt` on the range of `S_ε` is `𝒟ₜ S_ε`.** The bundle's `Dt_Seps_affine` field is this
equation followed by the definition of `DtSepsXast`. -/
theorem dtZero_SepsXast (d : ℕ) (ε : ℝ) (hε : 0 < ε) (t : ℝ) (h : Xast d 0) :
    dtZero d ε hε t (SepsXast d ε h) = DtSepsXast d ε hε t h := by
  have hex : ∃ x, SepsXast d ε x = SepsXast d ε h := ⟨h, rfl⟩
  rw [dtZero, dif_pos hex]
  congr 1
  exact SepsXast_injective d ε hex.choose_spec

/-- **`Dt` really is `∇_v − t∇_z` where it matters**: on the range of `S_ε` its `j`-th component
realizes the source-normalized symbol `i(η_j − t k_j)` applied to the *argument*, not to its
preimage.

This is the honesty certificate for `dtZero`: without it the definition would only be a name.
Stated as the difference of the two `srcRealizes` facts of `Concrete/Smoothing.lean`, since
`srcRealizes` is not additive as a proposition. -/
theorem srcRealizes_dtZero (d : ℕ) (ε : ℝ) (hε : 0 < ε) (t : ℝ) (h : Xast d 0) (j : Fin d) :
    srcRealizes d d (gradVSrcSymbol d ε j) (xastZeroIso d h)
        (xastZeroIso d (gradVSepsXast d ε hε h j)) ∧
      srcRealizes d d (gradZSrcSymbol d ε j) (xastZeroIso d h)
        (xastZeroIso d (gradZSepsXast d ε hε h j)) ∧
      dtZero d ε hε t (SepsXast d ε h) j
        = gradVSepsXast d ε hε h j - (t : ℂ) • gradZSepsXast d ε hε h j :=
  ⟨srcRealizes_gradVSepsXast d ε hε h j, srcRealizes_gradZSepsXast d ε hε h j, by
    rw [dtZero_SepsXast, DtSepsXast_apply]⟩

/-- `𝒟ₜ S_ε` written as the difference of the two gradient composites, at the `Pi` level rather
than componentwise -- the shape the bundle's `Dt_Seps_affine` field states. -/
theorem DtSepsXast_eq_sub (d : ℕ) (ε : ℝ) (hε : 0 < ε) (t : ℝ) (h : Xast d 0) :
    DtSepsXast d ε hε t h
      = gradVSepsXast d ε hε h - (t : ℂ) • gradZSepsXast d ε hε h := by
  funext j
  rw [DtSepsXast_apply, Pi.sub_apply, Pi.smul_apply]

/-! ## The operator record

Split out from the estimate bundle for the same reason `P16a`'s `linearizedOperators` is: inside a
single structure instance there is no name for the record under construction, so the `L₂` collapse
and the joint-continuity proof could not be stated *about* it. -/

/-- **The quadratic operator data** at `M = m = 0`: the honest smoothing operator `S_ε`, the
shifted gradient on its range, the honest field functional, and the honest tame product. Every
field is a genuine object -- nothing is `0`. -/
noncomputable def quadraticOperators (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (gradVf0 : Fin d → Xast d (0 + 0)) :
    RegularizedOperators d 0 0 (PhaseSupW d N) where
  Feps := FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0)
  Seps := SepsXast d ε
  inclMm := id
  Dt := dtZero d ε hε
  prodLow := prodLowConcrete d 0 N
  gradVf0 := gradVf0

/-- **The linear term, unfolded.** `L₁(t,f) = −𝓕_ε[f](t) · ∇_v f⁰`, exactly as in the linearized
instance -- `L₁` does not see `S_ε` at all. -/
theorem quadraticOperators_L1 (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (gradVf0 : Fin d → Xast d (0 + 0)) (t : ℝ) (f : Xast d 0) :
    L1 (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0) t f
      = -(prodLowConcrete d 0 N
          (FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0) f t) gradVf0) := rfl

/-- **The transport term, unfolded.** `L₂(t,f) = −S_ε(𝓕_ε[f](t) · 𝒟ₜ S_ε f)`, with `Dt` collapsed
on the range of `S_ε` by `dtZero_SepsXast` and `inclMm = id` discharged.

Contrast `P16a`'s `linearizedOperators_L2_eq_zero`: there the same term is `0`, which is what put
the `L²` ceiling within reach without the skew cancellation. Here it is the real thing. -/
theorem quadraticOperators_L2 (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (gradVf0 : Fin d → Xast d (0 + 0)) (t : ℝ) (f : Xast d 0) :
    L2 (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0) t f
      = (-(SepsXast d ε (prodLowConcrete d 0 N
          (FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0) f t)
          (DtSepsXast d ε hε t f))) : Xast d 0) := by
  simp only [L2, quadraticOperators, id_eq]
  rw [dtZero_SepsXast]

/-- **B3′ for the quadratic instance**: `(t,f) ↦ NL_ε(t,f)` is jointly continuous into `X_*`.

Both summands are handled by the same dominated-convergence core, at two different fixed points of
the second slot: `L₁` by `continuous_prodLowConcrete_FepsTotal` (second slot the constant
`∇_v f⁰`), and `L₂` by `continuous_prodLowConcrete_FepsTotal_varying` at second slot `𝒟ₜ S_ε f`,
which is jointly continuous because it is **affine in `t`** through two bounded composites -- that
affineness is exactly what `P16a` gate `G1` bought when it replaced the unsatisfiable
`gradV : X_*^{+m} →L[ℂ] X_*^{+m}` by the two composites (`DEC-P16-dt-bounded`). The outer `S_ε` is
a `ContinuousLinearMap`, so it composes for free.

As in the linearized case this is **not** obtained from continuity of `t ↦ Feps f t` in
`PhaseSupW`, which is false (`MATH-P16-feps-continuity`). -/
theorem quadraticOperators_NL_jointContinuous (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    (gradVf0 : Fin d → Xast d (0 + 0)) :
    Continuous (Function.uncurry
      (NLeps (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0))) := by
  -- the second slot of `L₂` is jointly continuous, because it is affine in `t`
  have hG : Continuous (Function.uncurry
      fun (t : ℝ) (x : Xast d 0) => DtSepsXast d ε hε t x) := by
    have he : (Function.uncurry fun (t : ℝ) (x : Xast d 0) => DtSepsXast d ε hε t x)
        = fun p : ℝ × Xast d 0 =>
            gradVSepsXast d ε hε p.2 - ((p.1 : ℝ) : ℂ) • gradZSepsXast d ε hε p.2 := by
      funext p
      exact DtSepsXast_eq_sub d ε hε p.1 p.2
    rw [he]
    exact ((gradVSepsXast d ε hε).continuous.comp continuous_snd).sub
      ((Complex.continuous_ofReal.comp continuous_fst).smul
        ((gradZSepsXast d ε hε).continuous.comp continuous_snd))
  -- Both summands are kept as `L₁`/`L₂` rather than unfolded: `L₂`'s codomain is `X_*` while the
  -- inner `S_ε` lands in `X_*^{+0}`, and although the two are `rfl`-equal a bare `+` between them
  -- does not elaborate (blueprint risk `R5`). Keeping `L₁ + L₂` fixes both at `X_*`.
  have c1 : Continuous fun p : ℝ × Xast d 0 =>
      L1 (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0) p.1 p.2 := by
    refine ((continuous_prodLowConcrete_FepsTotal d 0 N hε W hC_W hγW hW q hq hT
      (physicalOf d 0) gradVf0).neg).congr fun p => ?_
    exact (quadraticOperators_L1 d N hε W hC_W hγW hW q hq hT gradVf0 p.1 p.2).symm
  have c2 : Continuous fun p : ℝ × Xast d 0 =>
      L2 (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0) p.1 p.2 := by
    refine (((SepsXast d ε).continuous.comp
      (continuous_prodLowConcrete_FepsTotal_varying d 0 N hε W hC_W hγW hW q hq hT
        (physicalOf d 0) (fun t x => DtSepsXast d ε hε t x) hG)).neg).congr fun p => ?_
    exact (quadraticOperators_L2 d N hε W hC_W hγW hW q hq hT gradVf0 p.1 p.2).symm
  have key : Function.uncurry
      (NLeps (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0))
      = fun p : ℝ × Xast d 0 =>
          L1 (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0) p.1 p.2
            + L2 (quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0) p.1 p.2 := by
    funext p
    exact NLeps_eq_L1_add_L2 _ p.1 p.2
  rw [key]
  exact c1.add c2

/-! ## The bundle

A term of `ass:P00B-imported-estimates` with a **genuine, nonzero** `S_ε`. Every field is
discharged from landed material: A1/A2 from `Concrete/Field.lean` (through `linearizedCF`, which
is stated over an arbitrary `physRep` and so is reusable at the isometric one), A3 from
`Concrete/Smoothing.lean`, A4 from `Concrete/Product.lean`, B3′ above, and self-adjointness from
`Concrete/Smoothing.lean`.

The `v`-decay class is left a **parameter**. `P16a` took it at the honest `VDecayFlux` proposition
evaluated at the zero lift, which was available precisely because `S_ε = 0` there. Here there is
no such shortcut, and there is also no longer a reason to want one: `Concrete/IBP.lean` shows the
`v`-boundary flux vanishes from integrability alone, so `VDecayFlux` is not a necessary input for
the integration by parts. Nothing in the development consumes the `vDecay` field, so parameterizing
is the honest reading of a field that exists only because L8's stated surface carries it. -/

/-- **A term of `ass:P00B-imported-estimates` with `S_ε ≠ 0`**, at `M = m = 0`.

This is what `P16a` could not build: the transport term `L₂ = −S_ε(𝓕_ε·𝒟ₜ S_ε f)` is the honest
one, so `NL_ε` is the **full** `eq:reg-profile` right-hand side and not just its linear part.

The two narrowings — budget `M = 0` and the inclusion `physRep` — are in the module docstring;
neither is a proof failure and both are forced by measured obstructions
(`MATH-P16-smoothing-xast`, `MATH-P16-seps-smooth-lift`).

`Stage 7`'s existence machinery applies to it unchanged: `regularizedVP_localSolution`,
`regularizedVP_globalOfAprioriBound`, `mr2_maximalSolution` and `regularizedVP_gwp_headline` are
all generic over any term of this structure, so no ODE theory is reproved. -/
noncomputable def quadraticBundle (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc) :
    ImportedRegularizedEstimates d 0 0 N ε s r T (PhaseSupW d N) vdc where
  toRegularizedOperators := quadraticOperators d N hε W hC_W hγW hW q hq hT gradVf0
  hr := hr
  hs := hs
  physRep := physicalOf d 0
  physRep_dominated := physicalOf_dominated d 0
  CF := linearizedCF d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0)
  CS := (norm_DtSepsXast_le d hε hT).choose
  CP := (d : ℝ)
  CF_nonneg := linearizedCF_nonneg d 0 N hε W hC_W hγW hW q hq hT _
  CS_nonneg := (norm_DtSepsXast_le d hε hT).choose_spec.1
  CP_nonneg := Nat.cast_nonneg d
  field_bound := fun f t _ => linearizedCF_field_bound d 0 N hε W hC_W hγW hW q hq hT _ f t
  field_diff_bound := fun f g t _ =>
    linearizedCF_field_diff_bound d 0 N hε W hC_W hγW hW q hq hT _ f g t
  smoothing_bound := by
    intro h t ht
    change ‖SepsXast d ε h‖ + ‖dtZero d ε hε t (SepsXast d ε h)‖ ≤ _
    rw [dtZero_SepsXast]
    exact (norm_DtSepsXast_le d hε hT).choose_spec.2 h t ht
  tame_product := fun a b => norm_prodLowConcrete_le a b
  inclMm_norm_le := fun _ => le_rfl
  prodLowL := prodLowConcreteL d 0 N
  prodLow_eq := fun a b => prodLowConcrete_eq a b
  SepsL := SepsXast d ε
  Seps_eq := fun _ => rfl
  inclMmL := (ContinuousLinearMap.id ℂ (Xast d 0) : Xast d (0 + 0) →L[ℂ] Xast d 0)
  inclMm_eq := fun _ => rfl
  gradVSeps := gradVSepsXast d ε hε
  gradZSeps := gradZSepsXast d ε hε
  Dt_Seps_affine := by
    intro t h
    change dtZero d ε hε t (SepsXast d ε h) = _
    rw [dtZero_SepsXast, DtSepsXast_eq_sub]
  NL_jointContinuous :=
    quadraticOperators_NL_jointContinuous d N hε W hC_W hγW hW q hq hT gradVf0
  SepsPhys := fun u => SepsPhysCLM d ε u
  Seps_selfAdjoint := sepsPhys_selfAdjoint d ε
  vDecay := hvdc
  gradVf0_L2 := fun j => physicalOf d 0 (gradVf0 j)

/-! ## What the bundle's data actually is

Three `rfl` lemmas pinning the bundle to the honest objects, so that nobody can read the headline
below as a statement about a degenerate instance -- the `scatteringData_zero` failure mode. -/

/-- The bundle's field **is** the honest field functional of `eq:P00-field-functional`. -/
theorem quadraticBundle_Feps_apply (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc)
    (x : Xast d 0) (t : ℝ) :
    (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc).Feps x t
      = FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0) x t := rfl

/-- The bundle's smoothing operator **is** `eq:P00-regularizers`' `S_ε` -- not `0`, which is the
one field that separates this bundle from `P16a`'s. -/
theorem quadraticBundle_Seps_apply (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc) (x : Xast d 0) :
    (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc).Seps x
      = SepsXast d ε x := rfl

/-- The bundle's recovery **is** the carrier inclusion `A₀`, which at `M = 0` is the carrier ↔
physical identification (`physicalOf_zero_eq_xastZeroIso`). -/
theorem quadraticBundle_physRep_apply (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc) :
    (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc).physRep
      = physicalOf d 0 := rfl

/-! ## Non-vacuity: the transport term is a genuine operator

`run_acceleration.md` §7's failure mode is a bundle every field of which is discharged and which
says nothing. For `P16a` the discriminating fact was that `Feps` is not `0`
(`MATH-P16-nondegeneracy`, closed). Here there is a second and sharper one available at no cost:
`S_ε` itself is **injective**, hence very far from the zero operator that `linearizedBundle`
carries. That is the precise sense in which this bundle solves the *quadratic* equation. -/

/-- **The bundle's smoothing operator kills nothing.** `S_ε x = 0` only for `x = 0`, because the
Gaussian symbol never vanishes (`SepsXast_injective`).

This is the exact contrast with `P16a`: there `Seps = 0` annihilates everything, which is what
made `L₂` vanish identically and the `L²` ceiling reachable without the skew cancellation. -/
theorem quadraticBundle_Seps_ne_zero (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc)
    (x : Xast d 0) (hx : x ≠ 0) :
    (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc).Seps x ≠ 0 := by
  rw [quadraticBundle_Seps_apply]
  intro hzero
  exact hx ((SepsXast_eq_zero_iff d ε x).mp hzero)

/-- **The bundle's smoothing operator is nonzero at a concrete carrier element.**
`P16a`'s single-mode witness `singleModeXast` is nonzero in `L²` (`singleModeXast_ne_zero`), so
`S_ε` does not annihilate it. Discharges the previous lemma's hypothesis at landed data. -/
theorem quadraticBundle_Seps_singleMode_ne_zero (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc) (k0 : LatticeVec d) :
    (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc).Seps
      (singleModeXast d k0) ≠ 0 :=
  quadraticBundle_Seps_ne_zero d N hε W hC_W hγW hW q hq hT hr hs gradVf0 vdc hvdc
    (singleModeXast d k0) (singleModeXast_ne_zero d k0)

/-- **The reduction of `L₂`'s non-vanishing.** The transport term is nonzero as soon as the
concrete product it smooths is, by injectivity of `S_ε`. Together with `quadraticOperators_L2`
this places the whole question in `prodLowConcrete` and `DtSepsXast` — the same reduction
`linearizedBundle_NL_ne_zero_of_prod_ne` performs for `P16a`, and the same place where a witness
would have to be built. -/
theorem quadraticBundle_L2_ne_zero_of_prod_ne (d N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : (0 : ℝ) ≤ T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc)
    (t : ℝ) (f : Xast d 0)
    (h : prodLowConcrete d 0 N
      (FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0) f t)
      (DtSepsXast d ε hε t f) ≠ 0) :
    L2 (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0
      vdc hvdc).toRegularizedOperators t f ≠ 0 := by
  have hL2 : L2 (quadraticBundle d N hε W hC_W hγW hW q hq hT hr hs gradVf0
      vdc hvdc).toRegularizedOperators t f
      = (-(SepsXast d ε (prodLowConcrete d 0 N
          (FepsTotal d 0 N hε W hC_W hγW hW q hq hT (physicalOf d 0) f t)
          (DtSepsXast d ε hε t f))) : Xast d 0) :=
    quadraticOperators_L2 d N hε W hC_W hγW hW q hq hT gradVf0 t f
  rw [hL2, neg_ne_zero]
  intro hzero
  exact h ((SepsXast_eq_zero_iff d ε _).mp hzero)

/-! ## The headline for the quadratic equation

Stage 7's existence machinery is generic over any term of `ass:P00B-imported-estimates`, so the
GWP statement follows from the bundle by pure assembly -- no ODE theory is reproved. The one
remaining input is `hL2ceil`, which `Concrete/Ceiling.lean` now derives from the skew bridge
(`DEC-8`, closed).

**The skew bridge itself is a hypothesis, and that is the packet's one open item.** Constructing
`L2SkewBridgeData` for this bundle needs a smooth `2π`-periodic representative of `S_ε f(t)` --
register entry `MATH-P16-seps-smooth-lift`, whose restatement also records the prior obstruction
that forced the inclusion `physRep` above. So this theorem is the quadratic headline *modulo the
bridge*, and everything else in the chain is unconditional. -/

/-- **The P00 headline for the quadratic regularized profile equation**, at budget `M = 0`,
conditional only on the skew bridge.

For horizon `T > 0` and any datum `f_in ∈ X_*` there is `f : ℝ → X_*` which starts at the datum,
is a maximal solution reaching the horizon, obeys the verbatim `eq:P00-continuation` /
`eq:P00B-global-bound` finite-interval bound, and is unique among maximal solutions with that
datum -- for the **full** `eq:reg-profile` right-hand side, transport term included.

`regularizedVP_gwp_headline` at `quadraticBundle`, with `hL2ceil` supplied by
`hL2ceil_of_skewBridge`. Compare `regularizedVP_linearized_gwp`, which is the same statement for
the linear part with no hypothesis at all. -/
theorem regularizedVP_quadratic_gwp (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) {T : ℝ} (hT : 0 < T)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (gradVf0 : Fin d → Xast d (0 + 0)) (vdc : Prop) (hvdc : vdc) (f_in : Xast d 0)
    (hbridge : ∀ (f : ℝ → Xast d 0) (Tmax : ℝ), f 0 = f_in →
      AbstractODE.IsMaximalSolution
        (quadraticBundle d N hε W hC_W hγW hW q hq hT.le hr hs gradVf0 vdc hvdc).NL T f Tmax →
      ∀ t ∈ Set.Ico (0 : ℝ) Tmax,
        L2SkewBridgeData (2 * Real.pi)
          (quadraticBundle d N hε W hC_W hγW hW q hq hT.le hr hs gradVf0 vdc hvdc) f t) :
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
  regularizedVP_gwp_headline
    (quadraticBundle d N hε W hC_W hγW hW q hq hT.le hr hs gradVf0 vdc hvdc) hT f_in
    (hL2ceil_of_skewBridge _ f_in hbridge)

end RegularizedVP
