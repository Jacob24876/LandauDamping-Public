import LandauDamping.RegularizedVP.Concrete.SingleMode
import LandauDamping.Gevrey.Nonlinear.SepsWitness
import LandauDamping.Gevrey.Nonlinear.VelocityNorm
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.CLM
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Coefficient

/-!
# `A3` — the regularizer `S_ε` and its shifted gradient on the carrier, at budget `M = 0`

Layer G of `P16b` (blueprint items 28–30): the operator `S_ε` of `eq:P00-regularizers` built as a
genuine `ContinuousLinearMap` on the carrier `X_*`, its contraction bound, and the **joint**
bound of `lem:P00-Smap`,

    ‖S_ε h‖_{X_*} + ‖𝒟ₜ S_ε h‖_{X_*}  ≤  C_S ‖h‖_{X_*}   for `t ∈ [0,T]`,

with `𝒟ₜ = ∇_v − t∇_z` the free-transport shifted gradient.

## The regime: `M = 0`, and why the general-`M` statement is not here

`Xast d M = Lp ℂ 2 (muXast d M)` with `muXast d M = (muPhys d).withDensity (weightPMmix d M)` and
`weightPM d M v = ∑_{|α| ≤ M} (v^α)²` a **velocity-polynomial** weight.  Bounding
`‖S_ε x‖_{X_* d M}` therefore needs `‖v^α S_ε x‖ ≲ ∑_{β ≤ α} ‖v^β x‖`, and the two available
routes are both blocked in this packet:

* the **coefficient** route needs `Fcyl (v_j x) = i ∂_{η_j} (Fcyl x)` at the `Lp` level — the
  bridge that register entry `MATH-P15-Jeps-error-velocity` records as absent with its kernel
  route refuted.  The closest landed statement, `AnalysisBase`'s `noCommutatorBridge`
  (`HarmonicAnalysis/Cylinder/SourceNormalized/EtaDeriv.lean`), is gated on a
  `SchwartzPositionCoeff` hypothesis that a general carrier element does not have;
* the **physical** route needs the identification of the `v`-leg of the multiplier with a Gaussian
  convolution, i.e. a convolution theorem for `Fcyl`'s velocity leg at the `Lp` level.  Absent
  from both repositories and from Mathlib (which has `fourier_mul_convolution_eq` only for
  `L¹ ∩ C⁰` raw functions and for `SchwartzMap`s, never for `Lp` classes).

**At `M = 0` the difficulty evaporates**: `Aindex d 0 = {0}`, `weightPM d 0 ≡ 1` and
`muXast d 0 = muPhys d` (`Concrete/SingleMode.lean`'s `Aindex_zero`, `weightPM_zero`,
`muXast_zero`), so `Xast d 0` **is** the unweighted `CylinderFourier.CylinderL2 d d` and `S_ε` is a
bounded Fourier multiplier on it unconditionally.  `M = 0` is this packet's established witness
regime (see `Concrete/Assemble.lean`).  The general-`M` bound is deferred as register entry
`MATH-P16-smoothing-xast`; this module's page records it.

## The transport, and why it carries `coeFn` lemmas

`xastZeroIso d : Xast d 0 ≃ₗᵢ[ℂ] CylinderL2 d d` is built **by hand** out of the `MemLp`
transport across `muXast_zero`, not as a `cast`/`Eq.mpr` on the measure: `xastZeroFwd` is
`MemLp.toLp` of the carrier element's own representative, so `coeFn_xastZeroIso` — the statement
that the transport does not move the a.e.-class — is `MemLp.coeFn_toLp` and nothing more.  No
downstream proof in this file ever unfolds the transport; every one of them goes through
`coeFn_xastZeroIso`, `LinearIsometryEquiv.norm_map` or `apply_symm_apply`.

## The normalization: source-normalized symbols, dilated frequency

`eq:P00-regularizers`'s frequency variable is the source's, whose velocity transform is
`e^{-i v·η}`, while `AnalysisBase`'s `velocityFtₗᵢ` is Mathlib's `e^{-2πi⟪v,η⟫}`; the two differ by
the dilation `η ↦ η/(2π)` (audit finding A1).  So the symbol handed to
`CylinderFourier.multiplierCLM` is always the **dilated** one,
`p ↦ A (p.1, (2π) • p.2)`, and the statement that pins the operator to the source is the
`srcRealizes` characterization at the **undilated** `A`, obtained through
`CylinderFourier.srcRealizes_iff_realizes_dilate`.  Concretely:

* `S_ε` at `A = sepsSrcSymbol ε`, i.e. `σ_ε(k, η) = e^{-ε²⟨k,η⟩²}`;
* `∇_v S_ε` at `A = fun p => i η_j σ_ε(k, η)` (source-normalized: `∇_v ↔ i η`);
* `∇_z S_ε` at `A = fun p => i k_j σ_ε(k, η)` (`∇_z ↔ i k`).

## The constants

`S_ε` is a contraction: constant `1`, from `FieldTrace.sepsSymbol_le_one`, sharper than the
blueprint's opaque `C`.  Each gradient symbol is bounded by
`gradSepsConst d ε = H1Const ε 0 = κ₀ · μ₁ / ε` — the `β = 0` case of
`Nonlinear.abs_mixedBracket_mul_euclidCoordDerivFamily_sepsSymbol_le`, since
`|η_j| ≤ ‖η‖ ≤ ⟨k,η⟩` and `|k_j| ≤ |k| ≤ ⟨k,η⟩`.  **That constant is not uniform in `ε`, and no
`ε`-uniform bound exists** (`rem:P08-eps-dep`): at fixed `ε` the symbol `⟨k,η⟩σ_ε(k,η)` is bounded
only because of the Gaussian, and the rescaling `u = ε⟨k,η⟩` costs exactly one `ε^{-1}`.  The
bundle's `CS` is explicitly not uniform in `ε`, so this is the intended shape.  The joint constant
is `smoothingConst d ε T = 1 + (1 + T)·gradSepsConst d ε`.

Because the bound is only available for `0 < ε`, the two gradient operators and `𝒟ₜ S_ε` carry
`hε : 0 < ε` as an argument of their **definition**, so that the uniform symbol bound
`multiplierCLM` needs is available where the operator is formed.  `SepsXast` does not, its bound
being unconditional.

## Degenerate dimensions

At `d = 0` the cylinder is a one-point torus times a one-point Euclidean space, `Fin 0 → ℤ` is a
singleton and every `η` is `0`, so `σ_ε(0,0) = e^{-ε²}` and `SepsXast d ε` is multiplication by
that scalar; the gradient targets `Fin 0 → Xast 0 0` are the trivial group, so
`‖DtSepsXast 0 ε hε t h‖ = 0` and the joint bound holds with any nonnegative constant.  All
statements are true, none is vacuous.  At `d = 1` nothing degenerates: the lattice is `ℤ`, `η`
ranges over `ℝ`, and both gradients are the single multiplier at `i η σ_ε` resp. `i k σ_ε`.

## Type-level warning (blueprint risk `R5`)

The codomain of every operator below is written `Xast d (0 + 0)`, matching the blueprint's
`Xast d (M + 0)` at `M = 0`.  `Xast d (0 + 0)` is `rfl`-equal to `Xast d 0` but `simp`/`rw` treat
the two as distinct atoms, so **no proof here transports along `Nat.add_zero`**; where the
distinction surfaces it is discharged by a `show`, which checks up to `rfl`.
-/

/-! ### Elaboration note: the graded-degree-zero instances

Everything here lives at budget `M = 0`, so the carrier type is *syntactically* `↥(Xast d 0)` —
an `AddSubgroup`-coercion applied at index `0`.  That is exactly the pattern
`SetLike.GradeZero.inst*` and friends are keyed on (`Semiring (A 0)` for a `SetLike`-valued family
`A`), so every `SMul ℂ ↥(Xast d 0)` / `Module ℂ ↥(Xast d 0)` / `Norm ↥(Xast d 0)` synthesis tries
them, and each attempt opens the ~100-candidate search `SetLike ?σ (ZV d →ₘ[μ] ℂ)` with an
unknown first argument.  Measured: instance synthesis then exceeds the default
`synthInstance.maxHeartbeats` on *every* declaration mentioning `Xast d 0` (whereas a free budget
`M` fails the same subgoal immediately, which is why no earlier module in this tree hit it).
Mathlib itself flags these instances as "expensive to unify" in `DirectSum/Internal.lean`.

Erasing them here costs ~10 s per declaration instead of paying it; the erasure is **local to this
file** (Lean does not export attribute removal — the same idiom appears in
`Mathlib/Analysis/Normed/Lp/PiLp.lean` and `Mathlib/Data/Finsupp/ToDFinsupp.lean`), and no
statement in this module involves a graded algebra. -/

attribute [-instance] SetLike.GradeZero.instMonoid
attribute [-instance] SetLike.GradeZero.instCommMonoid
attribute [-instance] SetLike.GradeZero.instSemiring
attribute [-instance] SetLike.GradeZero.instCommSemiring
attribute [-instance] SetLike.GradeZero.instRing
attribute [-instance] SetLike.GradeZero.instCommRing
attribute [-instance] SetLike.GradeZero.instAlgebra

open MeasureTheory
open CylinderFourier

namespace RegularizedVP

open LandauDamping

/-! ## The carrier transport at `M = 0`

`muXast d 0 = muPhys d` (`muXast_zero`), so `L²(μ_0)` and `L²(μ_phys)` have the same members and
the same norm.  Built out of `MemLp.toLp` in both directions rather than as a measure `cast`, so
that the `coeFn` lemmas below are `MemLp.coeFn_toLp` and every downstream proof can stay at the
level of a.e.-classes. -/

/-- A property holds `μ_0`-a.e. iff it holds `μ_phys`-a.e., at `M = 0`. -/
theorem ae_muXast_zero_iff {d : ℕ} {P : ZV d → Prop} :
    (∀ᵐ p ∂(muXast d 0), P p) ↔ ∀ᵐ p ∂(muPhys d), P p := by
  rw [muXast_zero]

/-- `L²(μ_0)`-membership is `L²(μ_phys)`-membership, at `M = 0`. -/
theorem memLp_muXast_zero_iff {d : ℕ} (f : ZV d → ℂ) :
    MemLp f 2 (muXast d 0) ↔ MemLp f 2 (muPhys d) := by
  rw [muXast_zero]

theorem memLp_coeFn_xast_zero (d : ℕ) (x : Xast d 0) :
    MemLp (x : ZV d → ℂ) 2 (muPhys d) :=
  (memLp_muXast_zero_iff _).mp (Lp.memLp x)

theorem memLp_coeFn_cylinder_muXast_zero (d : ℕ) (F : CylinderL2 d d) :
    MemLp (F : ZV d → ℂ) 2 (muXast d 0) :=
  (memLp_muXast_zero_iff _).mpr (Lp.memLp F)

/-- The carrier element read as an unweighted `L²(μ_phys)` class. -/
noncomputable def xastZeroFwd (d : ℕ) (x : Xast d 0) : CylinderL2 d d :=
  (memLp_coeFn_xast_zero d x).toLp _

/-- The unweighted `L²(μ_phys)` class read as a carrier element. -/
noncomputable def xastZeroBwd (d : ℕ) (F : CylinderL2 d d) : Xast d 0 :=
  (memLp_coeFn_cylinder_muXast_zero d F).toLp _

theorem coeFn_xastZeroFwd (d : ℕ) (x : Xast d 0) :
    (xastZeroFwd d x : ZV d → ℂ) =ᵐ[muPhys d] (x : ZV d → ℂ) :=
  MemLp.coeFn_toLp _

theorem coeFn_xastZeroBwd (d : ℕ) (F : CylinderL2 d d) :
    (xastZeroBwd d F : ZV d → ℂ) =ᵐ[muXast d 0] (F : ZV d → ℂ) :=
  MemLp.coeFn_toLp _

theorem norm_xastZeroFwd (d : ℕ) (x : Xast d 0) : ‖xastZeroFwd d x‖ = ‖x‖ := by
  have h1 : ‖xastZeroFwd d x‖ = (eLpNorm ((x : ZV d → ℂ)) 2 (muPhys d)).toReal :=
    Lp.norm_toLp _ (memLp_coeFn_xast_zero d x)
  have h2 : ‖x‖ = (eLpNorm ((x : ZV d → ℂ)) 2 (muXast d 0)).toReal := Lp.norm_def x
  -- `rw [muXast_zero]` is not motive-correct here (`x`'s own type mentions `muXast d 0`), so the
  -- measure is moved by `congrArg` on a function whose *type* does not depend on it.
  have h3 : eLpNorm ((x : ZV d → ℂ)) 2 (muPhys d)
      = eLpNorm ((x : ZV d → ℂ)) 2 (muXast d 0) :=
    congrArg (fun μ : Measure (ZV d) => eLpNorm ((x : ZV d → ℂ)) 2 μ) (muXast_zero d).symm
  rw [h1, h2, h3]

theorem xastZeroFwd_add (d : ℕ) (x y : Xast d 0) :
    xastZeroFwd d (x + y) = xastZeroFwd d x + xastZeroFwd d y := by
  -- Both `have`s carry an explicit type: `Lp.coeFn_add` elaborates `x + y` with `Lp`'s own `Add`
  -- instance, while the goal carries the carrier's forwarded one, and the two are defeq but not
  -- syntactically equal — so `rw` would fail without pinning the statement first.
  have h4 : ((x + y : Xast d 0) : ZV d → ℂ)
      =ᵐ[muPhys d] (x : ZV d → ℂ) + (y : ZV d → ℂ) :=
    ae_muXast_zero_iff.mp (Lp.coeFn_add x y)
  have h5 : ((xastZeroFwd d x + xastZeroFwd d y : CylinderL2 d d) : ZV d → ℂ)
      =ᵐ[muPhys d] (xastZeroFwd d x : ZV d → ℂ) + (xastZeroFwd d y : ZV d → ℂ) :=
    Lp.coeFn_add _ _
  refine Lp_ext_of_coeFn (((coeFn_xastZeroFwd d (x + y)).trans h4).trans ?_)
  exact (h5.trans ((coeFn_xastZeroFwd d x).add (coeFn_xastZeroFwd d y))).symm

theorem xastZeroFwd_smul (d : ℕ) (c : ℂ) (x : Xast d 0) :
    xastZeroFwd d (c • x) = c • xastZeroFwd d x := by
  have h3 : ((c • x : Xast d 0) : ZV d → ℂ) =ᵐ[muPhys d] c • (x : ZV d → ℂ) :=
    ae_muXast_zero_iff.mp (Lp.coeFn_smul c x)
  have h4 : ((c • xastZeroFwd d x : CylinderL2 d d) : ZV d → ℂ)
      =ᵐ[muPhys d] c • (xastZeroFwd d x : ZV d → ℂ) :=
    Lp.coeFn_smul c _
  refine Lp_ext_of_coeFn ?_
  filter_upwards [coeFn_xastZeroFwd d (c • x), coeFn_xastZeroFwd d x, h3, h4]
    with p e1 e2 e3 e4
  rw [e1, e3, e4]
  simp only [Pi.smul_apply, e2]

theorem xastZeroBwd_xastZeroFwd (d : ℕ) (x : Xast d 0) :
    xastZeroBwd d (xastZeroFwd d x) = x :=
  Lp_ext_of_coeFn ((coeFn_xastZeroBwd d (xastZeroFwd d x)).trans
    (ae_muXast_zero_iff.mpr (coeFn_xastZeroFwd d x)))

theorem xastZeroFwd_xastZeroBwd (d : ℕ) (F : CylinderL2 d d) :
    xastZeroFwd d (xastZeroBwd d F) = F :=
  Lp_ext_of_coeFn ((coeFn_xastZeroFwd d (xastZeroBwd d F)).trans
    (ae_muXast_zero_iff.mp (coeFn_xastZeroBwd d F)))

/-- **The carrier is the unweighted mixed `L²`, at `M = 0`.**  A linear *isometry*, not merely a
bounded isomorphism: `μ_0 = μ_phys` on the nose (`muXast_zero`), so the two `eLpNorm`s are the
same number. -/
noncomputable def xastZeroIso (d : ℕ) : Xast d 0 ≃ₗᵢ[ℂ] CylinderL2 d d where
  toFun := xastZeroFwd d
  map_add' := xastZeroFwd_add d
  map_smul' := xastZeroFwd_smul d
  invFun := xastZeroBwd d
  left_inv := xastZeroBwd_xastZeroFwd d
  right_inv := xastZeroFwd_xastZeroBwd d
  norm_map' := norm_xastZeroFwd d

@[simp] theorem xastZeroIso_apply (d : ℕ) (x : Xast d 0) :
    xastZeroIso d x = xastZeroFwd d x := rfl

@[simp] theorem xastZeroIso_symm_apply (d : ℕ) (F : CylinderL2 d d) :
    (xastZeroIso d).symm F = xastZeroBwd d F := rfl

/-- **The transport does not move the a.e.-class.**  Without this every downstream statement
about `SepsXast` would be a statement about a `cast`. -/
theorem coeFn_xastZeroIso (d : ℕ) (x : Xast d 0) :
    ((xastZeroIso d x : CylinderFourier.Cylinder d d → ℂ))
      =ᵐ[RegularizedVP.muPhys d] ((x : RegularizedVP.ZV d → ℂ)) :=
  coeFn_xastZeroFwd d x

theorem coeFn_xastZeroIso_symm (d : ℕ) (F : CylinderL2 d d) :
    (((xastZeroIso d).symm F : RegularizedVP.ZV d → ℂ))
      =ᵐ[RegularizedVP.muXast d 0] ((F : CylinderFourier.Cylinder d d → ℂ)) :=
  coeFn_xastZeroBwd d F

/-! ## Bounded mixed multipliers on the carrier at `M = 0`

The transport of `CylinderFourier.multiplierCLM` through `xastZeroIso`.  Used four times below
(for `S_ε` and for the two gradient families), which is why it is factored out rather than
inlined; the `srcRealizes` lemma is what makes each instance a statement about the source's
symbol rather than about the dilated one. -/

/-- A uniformly bounded mixed multiplier as an operator on the carrier at `M = 0`.

The codomain is written `Xast d (0 + 0)` to match the blueprint's `Xast d (M + 0)`; it is
`rfl`-equal to `Xast d 0`. -/
noncomputable def multXast (d : ℕ) (m : MixedSymbol d d)
    (hm : AEStronglyMeasurable m (coeffMeasure d d)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C) :
    Xast d 0 →L[ℂ] Xast d (0 + 0) :=
  (xastZeroIso d).symm.toLinearIsometry.toContinuousLinearMap ∘L multiplierCLM m hm hC ∘L
    (xastZeroIso d).toLinearIsometry.toContinuousLinearMap

theorem multXast_apply (d : ℕ) (m : MixedSymbol d d)
    (hm : AEStronglyMeasurable m (coeffMeasure d d)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (x : Xast d 0) :
    multXast d m hm hC x = (xastZeroIso d).symm (multiplierCLM m hm hC (xastZeroIso d x)) := rfl

/-- The transported multiplier, read back on the coefficient side. -/
theorem xastZeroIso_multXast (d : ℕ) (m : MixedSymbol d d)
    (hm : AEStronglyMeasurable m (coeffMeasure d d)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (x : Xast d 0) :
    xastZeroIso d (multXast d m hm hC x) = multiplierCLM m hm hC (xastZeroIso d x) :=
  (xastZeroIso d).apply_symm_apply _

/-- The operator bound, transported: the isometry costs nothing. -/
theorem norm_multXast_le (d : ℕ) (m : MixedSymbol d d)
    (hm : AEStronglyMeasurable m (coeffMeasure d d)) {C : ℝ} (hC : ∀ p, ‖m p‖ ≤ C)
    (x : Xast d 0) : ‖multXast d m hm hC x‖ ≤ C * ‖x‖ := by
  change ‖((xastZeroIso d).symm (multiplierCLM m hm hC (xastZeroIso d x)) : Xast d 0)‖ ≤ C * ‖x‖
  rw [LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map (xastZeroIso d) x]
  exact norm_multiplierFun_le m hm hC _

/-- **The transported multiplier realizes the *source's* symbol.**  Stated at the undilated `A`,
which is the frequency variable of `eq:P00-regularizers`; the operator is built from the dilated
symbol `p ↦ A (p.1, 2π • p.2)`, and `srcRealizes_iff_realizes_dilate` is the bridge. -/
theorem srcRealizes_multXast (d : ℕ) (A : MixedSymbol d d)
    (hm : AEStronglyMeasurable (fun p : CoeffIndex d d => A (p.1, (2 * Real.pi) • p.2))
      (coeffMeasure d d))
    {C : ℝ} (hC : ∀ p : CoeffIndex d d, ‖A (p.1, (2 * Real.pi) • p.2)‖ ≤ C)
    (x : Xast d 0) :
    srcRealizes d d A (xastZeroIso d x)
      (xastZeroIso d (multXast d (fun p => A (p.1, (2 * Real.pi) • p.2)) hm hC x)) := by
  rw [srcRealizes_iff_realizes_dilate, xastZeroIso_multXast]
  exact realizes_multiplierCLM _ _ _ _

/-! ## The dilated regularizer symbol -/

/-- The dilated Gaussian regularizer symbol `p ↦ σ_ε(k, 2π η)`, i.e. the symbol
`CylinderFourier.multiplierCLM` must be fed so that the resulting operator realizes
`eq:P00-regularizers`'s `σ_ε` in the **source's** frequency variable. -/
noncomputable def sepsDilSymbol (d : ℕ) (ε : ℝ) : MixedSymbol d d :=
  fun p => Nonlinear.sepsSrcSymbol ε (p.1, (2 * Real.pi) • p.2)

theorem norm_sepsDilSymbol_le_one (d : ℕ) (ε : ℝ) (p : CoeffIndex d d) :
    ‖sepsDilSymbol d ε p‖ ≤ 1 :=
  Nonlinear.norm_sepsSrcSymbol_dilate_le_one ε p

theorem aestronglyMeasurable_sepsDilSymbol (d : ℕ) (ε : ℝ) :
    AEStronglyMeasurable (sepsDilSymbol d ε) (coeffMeasure d d) :=
  Nonlinear.aestronglyMeasurable_sepsSrcSymbol_dilate ε

/-! ## Item 28 — `S_ε` on the carrier -/

/-- **`S_ε` on the coefficient side**: the Fourier multiplier with symbol `σ_ε`, as a contraction
of `CylinderL2 d d = H_phys d`.  This is the operator `sepsPhys_selfAdjoint` is about. -/
noncomputable def SepsPhysCLM (d : ℕ) (ε : ℝ) : CylinderL2 d d →L[ℂ] CylinderL2 d d :=
  multiplierCLM (sepsDilSymbol d ε) (aestronglyMeasurable_sepsDilSymbol d ε)
    (norm_sepsDilSymbol_le_one d ε)

/-- **Item 28 — `S_ε` on the carrier** (`eq:P00-regularizers`), at budget `M = 0`.

`X_* → CylinderL2 → CylinderL2 → X_*`: the `M = 0` transport of the Fourier multiplier with
symbol `σ_ε(k, η) = e^{-ε²⟨k,η⟩²}`.  The statement that this *is* the source's `S_ε` is
`srcRealizes_SepsXast`, not the definition. -/
noncomputable def SepsXast (d : ℕ) (ε : ℝ) : Xast d 0 →L[ℂ] Xast d (0 + 0) :=
  multXast d (sepsDilSymbol d ε) (aestronglyMeasurable_sepsDilSymbol d ε)
    (norm_sepsDilSymbol_le_one d ε)

theorem xastZeroIso_SepsXast (d : ℕ) (ε : ℝ) (x : Xast d 0) :
    xastZeroIso d (SepsXast d ε x) = SepsPhysCLM d ε (xastZeroIso d x) :=
  xastZeroIso_multXast d _ _ _ x

/-- **`SepsXast` really is `eq:P00-regularizers`' `S_ε`**: its source-normalized mixed
coefficients are `σ_ε` times those of its argument.  This, and not the definition, is what pins
the operator to the source. -/
theorem srcRealizes_SepsXast (d : ℕ) (ε : ℝ) (x : Xast d 0) :
    srcRealizes d d (Nonlinear.sepsSrcSymbol ε) (xastZeroIso d x)
      (xastZeroIso d (SepsXast d ε x)) :=
  srcRealizes_multXast d (Nonlinear.sepsSrcSymbol ε) (aestronglyMeasurable_sepsDilSymbol d ε)
    (norm_sepsDilSymbol_le_one d ε) x

/-! ## Item 29 — `S_ε` is a contraction -/

/-- **Item 29 (`lem:P00-Smap`, first half).**  `‖S_ε h‖ ≤ ‖h‖`: the constant is `1`, from
`FieldTrace.sepsSymbol_le_one`.  Sharper than the blueprint's opaque `C`.

**Regime:** budget `M = 0`, every dimension `d` (including `d = 0`, where the carrier is
one-dimensional and `S_ε` is multiplication by `e^{-ε²}`), every `h`, and **every real `ε` with
no sign hypothesis** — only `ε²` enters `σ_ε`, so the bound `σ_ε ≤ 1` is unconditional. -/
theorem norm_SepsXast_le (d : ℕ) (ε : ℝ) (h : Xast d 0) : ‖SepsXast d ε h‖ ≤ ‖h‖ := by
  have h1 := norm_multXast_le d (sepsDilSymbol d ε) (aestronglyMeasurable_sepsDilSymbol d ε)
    (norm_sepsDilSymbol_le_one d ε) h
  rwa [one_mul] at h1

/-- The existential shape the bundle field consumes.  The witness is `C = 1`, bound **outside**
`h`.  Same regime as `norm_SepsXast_le`: budget `M = 0`, every `d`, every real `ε`. -/
theorem norm_SepsXast_le_const (d : ℕ) (ε : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ h : Xast d 0, ‖SepsXast d ε h‖ ≤ C * ‖h‖ :=
  ⟨1, zero_le_one, fun h => by rw [one_mul]; exact norm_SepsXast_le d ε h⟩

/-! ## Item 30 — the shifted gradient of `S_ε`

The `β = 0` case of `lem:P08-H1`, `|⟨k,η⟩ σ_ε(k,η)| ≤ κ₀ μ₁ / ε`, bounds **both** gradient
symbols at once, because `|η_j| ≤ ‖η‖ ≤ ⟨k,η⟩` and `|k_j| ≤ |k| ≤ ⟨k,η⟩`. -/

/-- **The gradient symbol bound**, `⟨k,η⟩ σ_ε(k,η) ≤ κ₀ ε^0 μ₁ / ε`: `lem:P08-H1` at `β = 0`,
where the derivative family is the identity (`CoordSobolev.euclidCoordDerivFamily_zero`).

**Regime:** `0 < ε` — essential, the constant carries an `ε^{-1}` — every dimension `d`, every
lattice frequency `k` and every velocity frequency `η`.  Not uniform in `ε`, and no `ε`-uniform
bound of this shape exists: `rem:P08-eps-dep`. -/
theorem abs_mixedBracket_mul_sepsSymbol_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    |mixedBracket k η * FieldTrace.sepsSymbol ε k η|
      ≤ Nonlinear.H1Const ε (fun _ : Fin d => (0 : ℕ)) := by
  have h := Nonlinear.abs_mixedBracket_mul_euclidCoordDerivFamily_sepsSymbol_le
    (fun _ : Fin d => (0 : ℕ)) hε k η
  rwa [CoordSobolev.euclidCoordDerivFamily_zero] at h

/-- The constant of the gradient half of `lem:P00-Smap` at `M = 0`: `H1Const ε 0 = κ₀ μ₁ / ε`.
**Not uniform in `ε`** — see the module docstring and `rem:P08-eps-dep`. -/
noncomputable def gradSepsConst (d : ℕ) (ε : ℝ) : ℝ :=
  Nonlinear.H1Const ε (fun _ : Fin d => (0 : ℕ))

theorem gradSepsConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 ≤ gradSepsConst d ε :=
  Nonlinear.H1Const_nonneg hε _

/-- The joint constant of `lem:P00-Smap` at `M = 0` and horizon `T`:
`1 + (1 + T)·gradSepsConst d ε`.  The `1` is `S_ε`'s own contraction constant, the `(1 + T)` pays
for `∇_v − t∇_z` at `t ∈ [0,T]`. -/
noncomputable def smoothingConst (d : ℕ) (ε T : ℝ) : ℝ :=
  1 + (1 + T) * gradSepsConst d ε

theorem smoothingConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ smoothingConst d ε T := by
  have hG : 0 ≤ gradSepsConst d ε := gradSepsConst_nonneg d hε
  have h1 : (0 : ℝ) ≤ 1 + T := by linarith
  have h2 : (0 : ℝ) ≤ (1 + T) * gradSepsConst d ε := mul_nonneg h1 hG
  rw [smoothingConst]
  linarith

/-- **The scalar bound behind both gradient symbols.**  A symbol of the shape
`i · c · σ_ε(k, η)` with `|c| ≤ ⟨k, η⟩` has modulus at most `H1Const ε 0`.  Both gradient symbols
are of this shape: `c = η_j` with `|η_j| ≤ ‖η‖ ≤ ⟨k,η⟩`, and `c = k_j` with
`|k_j| ≤ |k| ≤ ⟨k,η⟩`. -/
theorem norm_I_mul_ofReal_mul_seps_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : |c| ≤ mixedBracket k η) :
    ‖Complex.I * (c : ℂ) * ((FieldTrace.sepsSymbol ε k η : ℝ) : ℂ)‖
      ≤ Nonlinear.H1Const ε (fun _ : Fin d => (0 : ℕ)) := by
  have hs : (0 : ℝ) ≤ FieldTrace.sepsSymbol ε k η := FieldTrace.sepsSymbol_nonneg ε k η
  have hval : ‖Complex.I * (c : ℂ) * ((FieldTrace.sepsSymbol ε k η : ℝ) : ℂ)‖
      = |c| * FieldTrace.sepsSymbol ε k η := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs]
  have h1 : |c| * FieldTrace.sepsSymbol ε k η
      ≤ mixedBracket k η * FieldTrace.sepsSymbol ε k η :=
    mul_le_mul_of_nonneg_right hc hs
  have h2 : mixedBracket k η * FieldTrace.sepsSymbol ε k η
      ≤ Nonlinear.H1Const ε (fun _ : Fin d => (0 : ℕ)) :=
    (le_abs_self _).trans (abs_mixedBracket_mul_sepsSymbol_le hε k η)
  rw [hval]
  linarith

/-! ### The two gradient symbols -/

/-- The `j`-th **source-normalized velocity-gradient** symbol of `S_ε`: `i η_j σ_ε(k, η)`
(`∇_v ↔ i η` in the source's frequency variable). -/
noncomputable def gradVSrcSymbol (d : ℕ) (ε : ℝ) (j : Fin d) : MixedSymbol d d :=
  fun p => Complex.I * ((p.2 j : ℝ) : ℂ) * Nonlinear.sepsSrcSymbol ε p

/-- The `j`-th **source-normalized spatial-gradient** symbol of `S_ε`: `i k_j σ_ε(k, η)`
(`∇_z ↔ i k`). -/
noncomputable def gradZSrcSymbol (d : ℕ) (ε : ℝ) (j : Fin d) : MixedSymbol d d :=
  fun p => Complex.I * ((p.1 j : ℝ) : ℂ) * Nonlinear.sepsSrcSymbol ε p

/-- The dilated velocity-gradient symbol, i.e. what `multiplierCLM` is fed. -/
noncomputable def gradVDilSymbol (d : ℕ) (ε : ℝ) (j : Fin d) : MixedSymbol d d :=
  fun p => gradVSrcSymbol d ε j (p.1, (2 * Real.pi) • p.2)

/-- The dilated spatial-gradient symbol, i.e. what `multiplierCLM` is fed. -/
noncomputable def gradZDilSymbol (d : ℕ) (ε : ℝ) (j : Fin d) : MixedSymbol d d :=
  fun p => gradZSrcSymbol d ε j (p.1, (2 * Real.pi) • p.2)

/-- The velocity-gradient symbol bound: `|2π η_j| σ_ε(k, 2π η) ≤ κ₀ μ₁ / ε`, from
`|η_j| ≤ ‖η‖ ≤ ⟨k,η⟩`.  **Regime:** `0 < ε`, every `d`, every coordinate `j` and every
coefficient index; the bound is uniform in `(k, η)` and **not** uniform in `ε`. -/
theorem norm_gradVDilSymbol_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) (j : Fin d) (p : CoeffIndex d d) :
    ‖gradVDilSymbol d ε j p‖ ≤ gradSepsConst d ε := by
  have hc : |(((2 * Real.pi) • p.2 : EuclideanSpace ℝ (Fin d)) j)|
      ≤ mixedBracket p.1 ((2 * Real.pi) • p.2) :=
    (abs_apply_le_norm ((2 * Real.pi) • p.2) j).trans
      (norm_le_mixedBracket p.1 ((2 * Real.pi) • p.2))
  exact norm_I_mul_ofReal_mul_seps_le
    (c := (((2 * Real.pi) • p.2 : EuclideanSpace ℝ (Fin d)) j)) hε p.1
    ((2 * Real.pi) • p.2) hc

/-- The spatial-gradient symbol bound: `|k_j| σ_ε(k, 2π η) ≤ κ₀ μ₁ / ε`, from
`|k_j| ≤ |k| ≤ ⟨k,η⟩` (the lattice norm, **not** the `Pi` sup norm `‖k‖`).  Same regime as
`norm_gradVDilSymbol_le`: `0 < ε`, every `d`, `j` and coefficient index. -/
theorem norm_gradZDilSymbol_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) (j : Fin d) (p : CoeffIndex d d) :
    ‖gradZDilSymbol d ε j p‖ ≤ gradSepsConst d ε := by
  have hlat : |((p.1 j : ℤ) : ℝ)| ≤ latticeNorm p.1 :=
    abs_apply_le_norm (latticeToEuclidean p.1) j
  have hc : |((p.1 j : ℤ) : ℝ)| ≤ mixedBracket p.1 ((2 * Real.pi) • p.2) :=
    hlat.trans (latticeNorm_le_mixedBracket p.1 ((2 * Real.pi) • p.2))
  exact norm_I_mul_ofReal_mul_seps_le (c := ((p.1 j : ℤ) : ℝ)) hε p.1
    ((2 * Real.pi) • p.2) hc

theorem continuous_gradVDilSymbol_slice (d : ℕ) (ε : ℝ) (j : Fin d) (k : Fin d → ℤ) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) => gradVDilSymbol d ε j (k, η) := by
  have hsmul : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      ((2 * Real.pi) • η : EuclideanSpace ℝ (Fin d)) := continuous_const_smul _
  have hproj : Continuous fun η : EuclideanSpace ℝ (Fin d) => (η j : ℝ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have h1 : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      Complex.I * (((((2 * Real.pi) • η : EuclideanSpace ℝ (Fin d)) j : ℝ)) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (hproj.comp hsmul))
  have h2 : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      ((FieldTrace.sepsSymbol ε k ((2 * Real.pi) • η) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((Nonlinear.contDiff_sepsSymbol (d := d) (n := d) ε k).continuous.comp hsmul)
  exact h1.mul h2

theorem continuous_gradZDilSymbol_slice (d : ℕ) (ε : ℝ) (j : Fin d) (k : Fin d → ℤ) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) => gradZDilSymbol d ε j (k, η) := by
  have hsmul : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      ((2 * Real.pi) • η : EuclideanSpace ℝ (Fin d)) := continuous_const_smul _
  have h2 : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      ((FieldTrace.sepsSymbol ε k ((2 * Real.pi) • η) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((Nonlinear.contDiff_sepsSymbol (d := d) (n := d) ε k).continuous.comp hsmul)
  have h1 : Continuous fun _ : EuclideanSpace ℝ (Fin d) =>
      Complex.I * (((k j : ℤ) : ℝ) : ℂ) := continuous_const
  exact h1.mul h2

theorem aestronglyMeasurable_gradVDilSymbol (d : ℕ) (ε : ℝ) (j : Fin d) :
    AEStronglyMeasurable (gradVDilSymbol d ε j) (coeffMeasure d d) :=
  aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
    (continuous_gradVDilSymbol_slice d ε j k).aestronglyMeasurable

theorem aestronglyMeasurable_gradZDilSymbol (d : ℕ) (ε : ℝ) (j : Fin d) :
    AEStronglyMeasurable (gradZDilSymbol d ε j) (coeffMeasure d d) :=
  aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
    (continuous_gradZDilSymbol_slice d ε j k).aestronglyMeasurable

/-! ### The gradient operators and `𝒟ₜ S_ε` -/

/-- **`∇_v S_ε` on the carrier at `M = 0`**, componentwise: the `j`-th component is the multiplier
at `i η_j σ_ε(k, η)`.

`hε : 0 < ε` is an argument of the *definition*, because the symbol is unbounded at `ε = 0` and
`multiplierCLM` needs a uniform bound. -/
noncomputable def gradVSepsXast (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Xast d 0 →L[ℂ] (Fin d → Xast d (0 + 0)) :=
  ContinuousLinearMap.pi fun j =>
    multXast d (gradVDilSymbol d ε j) (aestronglyMeasurable_gradVDilSymbol d ε j)
      (norm_gradVDilSymbol_le d hε j)

/-- **`∇_z S_ε` on the carrier at `M = 0`**, componentwise: the `j`-th component is the multiplier
at `i k_j σ_ε(k, η)`. -/
noncomputable def gradZSepsXast (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Xast d 0 →L[ℂ] (Fin d → Xast d (0 + 0)) :=
  ContinuousLinearMap.pi fun j =>
    multXast d (gradZDilSymbol d ε j) (aestronglyMeasurable_gradZDilSymbol d ε j)
      (norm_gradZDilSymbol_le d hε j)

theorem gradVSepsXast_apply (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : Xast d 0) (j : Fin d) :
    gradVSepsXast d ε hε x j
      = multXast d (gradVDilSymbol d ε j) (aestronglyMeasurable_gradVDilSymbol d ε j)
          (norm_gradVDilSymbol_le d hε j) x := rfl

theorem gradZSepsXast_apply (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : Xast d 0) (j : Fin d) :
    gradZSepsXast d ε hε x j
      = multXast d (gradZDilSymbol d ε j) (aestronglyMeasurable_gradZDilSymbol d ε j)
          (norm_gradZDilSymbol_le d hε j) x := rfl

/-- **The `j`-th component of `∇_v S_ε` realizes `i η_j σ_ε`** in the source's frequency
variable. -/
theorem srcRealizes_gradVSepsXast (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : Xast d 0) (j : Fin d) :
    srcRealizes d d (gradVSrcSymbol d ε j) (xastZeroIso d x)
      (xastZeroIso d (gradVSepsXast d ε hε x j)) :=
  srcRealizes_multXast d (gradVSrcSymbol d ε j) (aestronglyMeasurable_gradVDilSymbol d ε j)
    (norm_gradVDilSymbol_le d hε j) x

/-- **The `j`-th component of `∇_z S_ε` realizes `i k_j σ_ε`** in the source's frequency
variable. -/
theorem srcRealizes_gradZSepsXast (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : Xast d 0) (j : Fin d) :
    srcRealizes d d (gradZSrcSymbol d ε j) (xastZeroIso d x)
      (xastZeroIso d (gradZSepsXast d ε hε x j)) :=
  srcRealizes_multXast d (gradZSrcSymbol d ε j) (aestronglyMeasurable_gradZDilSymbol d ε j)
    (norm_gradZDilSymbol_le d hε j) x

/-- **The free-transport shifted gradient of `S_ε`**, `𝒟ₜ S_ε = ∇_v S_ε − t ∇_z S_ε`. -/
noncomputable def DtSepsXast (d : ℕ) (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Xast d 0 →L[ℂ] (Fin d → Xast d (0 + 0)) :=
  gradVSepsXast d ε hε - (t : ℂ) • gradZSepsXast d ε hε

theorem DtSepsXast_apply (d : ℕ) (ε : ℝ) (hε : 0 < ε) (t : ℝ) (x : Xast d 0) (j : Fin d) :
    DtSepsXast d ε hε t x j
      = gradVSepsXast d ε hε x j - (t : ℂ) • gradZSepsXast d ε hε x j := by
  simp only [DtSepsXast, ContinuousLinearMap.coe_sub', ContinuousLinearMap.coe_smul',
    Pi.sub_apply, Pi.smul_apply]

theorem norm_gradVSepsXast_apply_le (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : Xast d 0) (j : Fin d) :
    ‖gradVSepsXast d ε hε x j‖ ≤ gradSepsConst d ε * ‖x‖ := by
  rw [gradVSepsXast_apply]
  exact norm_multXast_le d (gradVDilSymbol d ε j) (aestronglyMeasurable_gradVDilSymbol d ε j)
    (norm_gradVDilSymbol_le d hε j) x

theorem norm_gradZSepsXast_apply_le (d : ℕ) (ε : ℝ) (hε : 0 < ε) (x : Xast d 0) (j : Fin d) :
    ‖gradZSepsXast d ε hε x j‖ ≤ gradSepsConst d ε * ‖x‖ := by
  rw [gradZSepsXast_apply]
  exact norm_multXast_le d (gradZDilSymbol d ε j) (aestronglyMeasurable_gradZDilSymbol d ε j)
    (norm_gradZDilSymbol_le d hε j) x

/-- **A3 — item 30, the joint bound of `lem:P00-Smap`** at budget `M = 0`.

`‖S_ε h‖ + ‖𝒟ₜ S_ε h‖ ≤ C_S ‖h‖` uniformly for `t ∈ [0,T]`, with
`C_S = smoothingConst d ε T = 1 + (1+T)·gradSepsConst d ε` bound **outside** `h` and `t`.

The `Fin d`-indexed target carries the `Pi` sup norm, which is what the bundle's `A3` field means
after `P16a` G2 (`RegularizedVP/Field.lean`'s `smoothing_bound`).

**Regime:** budget `M = 0`, `0 < ε`, horizon `0 ≤ T`, the time interval `t ∈ [0,T]` (only
`0 ≤ t ≤ T` is used, through `|t| ≤ T`), every `h` and every dimension `d`.  At `d = 0` the
target is the trivial group and the `𝒟ₜ` term vanishes, so the statement collapses to the `S_ε`
half — true, and the reason `pi_norm_le_iff_of_nonneg` is applied with an already-nonnegative
bound.  `C_S` is **not** uniform in `ε`; see `rem:P08-eps-dep`. -/
theorem norm_DtSepsXast_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ (0 : ℝ), ∀ (h : Xast d 0) (t : ℝ), t ∈ Set.Icc (0 : ℝ) T →
      ‖SepsXast d ε h‖ + ‖DtSepsXast d ε hε t h‖ ≤ C * ‖h‖ := by
  have hG : 0 ≤ gradSepsConst d ε := gradSepsConst_nonneg d hε
  refine ⟨smoothingConst d ε T, smoothingConst_nonneg d hε hT, fun h t ht => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hx : (0 : ℝ) ≤ ‖h‖ := norm_nonneg h
  have hbound : (0 : ℝ) ≤ (1 + T) * gradSepsConst d ε * ‖h‖ := by
    have h1 : (0 : ℝ) ≤ 1 + T := by linarith
    exact mul_nonneg (mul_nonneg h1 hG) hx
  -- the shifted-gradient half, componentwise against the `Pi` sup norm
  have hDt : ‖DtSepsXast d ε hε t h‖ ≤ (1 + T) * gradSepsConst d ε * ‖h‖ := by
    refine (pi_norm_le_iff_of_nonneg hbound).mpr fun j => ?_
    have hV : ‖gradVSepsXast d ε hε h j‖ ≤ gradSepsConst d ε * ‖h‖ :=
      norm_gradVSepsXast_apply_le d ε hε h j
    have hZ : ‖gradZSepsXast d ε hε h j‖ ≤ gradSepsConst d ε * ‖h‖ :=
      norm_gradZSepsXast_apply_le d ε hε h j
    have hsm : ‖(t : ℂ) • gradZSepsXast d ε hε h j‖
        = |t| * ‖gradZSepsXast d ε hε h j‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have htri : ‖gradVSepsXast d ε hε h j - (t : ℂ) • gradZSepsXast d ε hε h j‖
        ≤ ‖gradVSepsXast d ε hε h j‖ + ‖(t : ℂ) • gradZSepsXast d ε hε h j‖ :=
      norm_sub_le _ _
    have hmul : |t| * ‖gradZSepsXast d ε hε h j‖ ≤ T * (gradSepsConst d ε * ‖h‖) := by
      rw [abs_of_nonneg ht0]
      exact mul_le_mul htT hZ (norm_nonneg _) (le_trans ht0 htT)
    rw [DtSepsXast_apply]
    calc ‖gradVSepsXast d ε hε h j - (t : ℂ) • gradZSepsXast d ε hε h j‖
        ≤ ‖gradVSepsXast d ε hε h j‖ + ‖(t : ℂ) • gradZSepsXast d ε hε h j‖ := htri
      _ ≤ gradSepsConst d ε * ‖h‖ + T * (gradSepsConst d ε * ‖h‖) := by
          rw [hsm]; linarith
      _ = (1 + T) * gradSepsConst d ε * ‖h‖ := by ring
  have hS : ‖SepsXast d ε h‖ ≤ ‖h‖ := norm_SepsXast_le d ε h
  have hsum : ‖h‖ + (1 + T) * gradSepsConst d ε * ‖h‖ = smoothingConst d ε T * ‖h‖ := by
    rw [smoothingConst]; ring
  linarith

/-! ## `S_ε` is self-adjoint on `H_phys`

A Fourier multiplier with a **real** symbol is self-adjoint.  `Fcyl` is a `LinearIsometryEquiv`,
so it preserves the inner product; on the coefficient side the inner product is an integral, and
`σ_ε` being real makes `conj (σ_ε · a) · b = conj a · (σ_ε · b)` pointwise.  `Fcyl` itself is
never unfolded — the argument goes through `realizes_multiplierCLM`. -/

/-- **`S_ε` is self-adjoint on `H_phys d = CylinderL2 d d`.**  Its symbol `σ_ε` is real. -/
theorem sepsPhys_selfAdjoint (d : ℕ) (ε : ℝ) (u v : CylinderL2 d d) :
    inner ℂ (SepsPhysCLM d ε u) v = inner ℂ u (SepsPhysCLM d ε v) := by
  have hu : (Fcyl d d (SepsPhysCLM d ε u) : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d]
        fun p => sepsDilSymbol d ε p * (Fcyl d d u : CoeffIndex d d → ℂ) p :=
    realizes_multiplierCLM (sepsDilSymbol d ε) (aestronglyMeasurable_sepsDilSymbol d ε)
      (norm_sepsDilSymbol_le_one d ε) u
  have hv : (Fcyl d d (SepsPhysCLM d ε v) : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d]
        fun p => sepsDilSymbol d ε p * (Fcyl d d v : CoeffIndex d d → ℂ) p :=
    realizes_multiplierCLM (sepsDilSymbol d ε) (aestronglyMeasurable_sepsDilSymbol d ε)
      (norm_sepsDilSymbol_le_one d ε) v
  have hreal : ∀ p : CoeffIndex d d,
      (starRingEnd ℂ) (sepsDilSymbol d ε p) = sepsDilSymbol d ε p := by
    intro p
    simp only [sepsDilSymbol, Nonlinear.sepsSrcSymbol_apply, Complex.conj_ofReal]
  rw [← inner_Fcyl d d (SepsPhysCLM d ε u) v, ← inner_Fcyl d d u (SepsPhysCLM d ε v),
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with p h1 h2
  simp only [RCLike.inner_apply, h1, h2, map_mul, hreal p]
  ring

end RegularizedVP
