import Mathlib
import AnalysisBase.HarmonicAnalysis.GaussProfile
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FtEquiv
import LandauDamping.Gevrey.Background.Tensor
import LandauDamping.Gevrey.Nonlinear.Interface
import LandauDamping.Gevrey.Nonlinear.VelocityWeight

/-!
# P08 Stage C, slice S4 — the finite-mode Gaussian packet and its mixed coefficient

The nonvacuity programme for `Nonlinear.MainData` needs *one* concrete element of
`CylinderL2 d d` whose source-normalized coefficient is a **named function of `(k, η)`, pointwise**
— not merely a.e., because `IsMultCoeff`, `IsWeightCoeff` and `IsDtCoeff` are all stated pointwise
in `(k, η)` and the shifted frequencies `η − t·k` they evaluate at are null sets for the `Lp`-based
`srcCoeff`.

This module builds that element:

> a **packet** is a finite mode set `S ⊆ ℤ^d` together with a family of `AnalysisBase` Gaussian
> profiles `Φ_k` (a temperate symbol times `e^{-τ‖η‖²}`) vanishing off `S`, conjugate-symmetric
> under `k ↦ -k`. Its element is `∑_{ℓ ∈ S} e_ℓ ⊗ (Φ_ℓ)^∨`, and its coefficient is
> `srcCoeffIntegral d d (P.elt hτ) k η = Φ_k(η)` **for every `k` and every `η`**
> (`Packet.srcCoeffIntegral_elt`).

## Regime

Every `d`, every `τ > 0`, every finite mode set, every profile family. No summability hypothesis
appears anywhere: the mode sum is a `Finset` sum, so the interchange that
`Background.mFourierCoeff_torusSynthesis_mul` performs is applied to a family that vanishes off a
finite set and is therefore absolutely summable outright.

## What this is *not*

`Packet.srcCoeffIntegral_elt` is **not** a rebuild of the single-tensor coefficient identity.
`Background.mixedCoeff_tensor` (`Gevrey/Background/Tensor.lean`) already proves that, in more
generality (an arbitrary absolutely summable position family against *one* velocity factor). What
is new here is that the velocity factor **depends on the mode**, which is what a packet needs and
what a single tensor cannot give: at a fixed velocity `v` the packet's position slice is
`Background.torusSynthesis` of the *`v`-dependent* family `ℓ ↦ (Φ_ℓ)^∨(v)`, and the mode sum is
collapsed by `Background.mFourierCoeff_torusSynthesis_mul` at `c = 1`.

## Implementation note — why the elementary tensor is named

`cylinderMeasure d d` and `(torusMeasure d).prod volume` are definitionally equal (`rfl`), but they
are *different terms*, so the `Lp` coercion and inner-product instances they carry are not
syntactically equal and `rw` with `ProductL2TensorDensity.coeFn_tprodL2` / `inner_tprodL2` fails on
a goal stated at `CylinderL2 d d`. `Packet.eltTerm` names the tensor at `CylinderL2 d d` once, and
`coeFn_eltTerm` / `inner_eltTerm` are the two bridges — each proved by `exact` (which checks
definitional equality) rather than by rewriting. Everything downstream uses the bridges.

## Register

* `Packet.integrable_fiberCoeff_elt` fires `MATH-P08-Seps-fibre-L1`: an
  `Integrable (fiberCoeff Ψ k)` is proved here, at packet data. It remains open for a general
  bounded-multiplier image, which is the case `Gevrey/Nonlinear/SepsWitness.lean` cannot discharge.
* `Packet.inner_elt` is the lemma that exhibits the single-mode trap: two packets pair only through
  `S ∩ S'`, so a witness carried on one mode has all four terms of `eq:P08-decomp` annihilated by
  orthogonality. It is the measured reason the recommended mode set is `{0, ±ℓ₀, ±2ℓ₀}`.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier InnerProductSpace SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ} {τ : ℝ}

/-! ## V24 — the packet -/

/-- **A finite-mode Gaussian packet of width `τ`.**

`S` is the mode set and `Φ` the family of `AnalysisBase` Gaussian profiles (a temperate symbol
times `e^{-τ‖η‖²}`).

⚠️ **Conjugate symmetry is deliberately *not* a field.** The blueprint's V24 carried
`hneg : ∀ k, -k ∈ S ↔ k ∈ S` and `hconj : ∀ k η, (Φ (-k)).mu η = conj ((Φ k).mu (-η))` as structure
fields; that was measured to be the wrong place for them. Every closure constructor of
`Witness/PacketOps.lean` would then have to *discharge* them, and for `Packet.velMul` that means
proving `∂^γ_η (conj ∘ Φ ∘ neg) = (-1)^{|γ|} conj ∘ (∂^γ_η Φ) ∘ neg` through the whole
coordinate-by-coordinate fold — work that nothing in slices S4–S6 consumes, since realness is only
needed for `MainData`'s `hureal` at the *lift* (slice S7). They are `Nonlinear.Witness.Packet.Real`
instead, a predicate, which is strictly more general and is exactly the shape the blueprint's own
V35 gives them.

Regime: every `d`, every real `τ` (positivity of `τ` is a hypothesis of the *element*, not of the
structure), every finite `S`. -/
structure Packet (d : ℕ) (τ : ℝ) where
  /-- The finite mode set. -/
  S : Finset (Fin d → ℤ)
  /-- The velocity profile carried by each mode, on the Fourier side. -/
  Φ : (Fin d → ℤ) → GaussProfile d τ
  /-- Modes outside `S` carry the zero profile. -/
  hsupp : ∀ k ∉ S, (Φ k).mu = 0

namespace Packet

/-- A mode outside the mode set carries the zero Schwartz map. -/
theorem toSchwartz_eq_zero (hτ : 0 < τ) (P : Packet d τ) {k : Fin d → ℤ} (hk : k ∉ P.S) :
    (P.Φ k).toSchwartz hτ = 0 := by
  ext η
  have hmu : (P.Φ k).mu η = 0 := congrFun (P.hsupp k hk) η
  rw [GaussProfile.toSchwartz_apply, hmu, zero_mul, SchwartzMap.zero_apply]

/-- A mode outside the mode set carries the zero velocity function. -/
theorem toVel_eq_zero (hτ : 0 < τ) (P : Packet d τ) {k : Fin d → ℤ} (hk : k ∉ P.S) :
    (P.Φ k).toVel hτ = 0 := by
  rw [GaussProfile.toVel, toSchwartz_eq_zero hτ P hk, map_zero]

/-! ## V25 — the element -/

/-- The `ℓ`-th velocity leg of a packet, as an `L²` class. -/
def velLp (hτ : 0 < τ) (P : Packet d τ) (ℓ : Fin d → ℤ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ((P.Φ ℓ).toVel hτ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The `ℓ`-th elementary tensor `e_ℓ ⊗ (Φ_ℓ)^∨` of a packet, **named at `CylinderL2 d d`** — see
the module docstring for why the name is load-bearing. -/
def eltTerm (hτ : 0 < τ) (P : Packet d τ) (ℓ : Fin d → ℤ) : CylinderL2 d d :=
  ProductL2TensorDensity.tprodL2 (UnitAddTorus.mFourierLp 2 ℓ) (P.velLp hτ ℓ)

/-- **V25.** The packet's `L²` element `∑_{ℓ ∈ S} e_ℓ ⊗ (Φ_ℓ)^∨`. -/
def elt (hτ : 0 < τ) (P : Packet d τ) : CylinderL2 d d :=
  ∑ ℓ ∈ P.S, P.eltTerm hτ ℓ

theorem elt_eq_sum (hτ : 0 < τ) (P : Packet d τ) :
    P.elt hτ = ∑ ℓ ∈ P.S, P.eltTerm hτ ℓ := rfl

/-! ## V26 — the element's representative -/

/-- **The first bridge across `cylinderMeasure = (torusMeasure).prod volume`**: the elementary
tensor's representative, stated at `CylinderL2 d d`. -/
theorem coeFn_eltTerm (hτ : 0 < τ) (P : Packet d τ) (ℓ : Fin d → ℤ) :
    ((P.eltTerm hτ ℓ : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d]
        fun p => ((UnitAddTorus.mFourierLp 2 ℓ : Lp ℂ 2 (torusMeasure d)) :
              UnitAddTorus (Fin d) → ℂ) p.1
            * ((P.velLp hτ ℓ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
              EuclideanSpace ℝ (Fin d) → ℂ) p.2 :=
  ProductL2TensorDensity.coeFn_tprodL2 _ _

/-- The elementary tensor's representative, with both legs replaced by their continuous
representatives. -/
theorem coeFn_eltTerm' (hτ : 0 < τ) (P : Packet d τ) (ℓ : Fin d → ℤ) :
    ((P.eltTerm hτ ℓ : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d]
        fun p => UnitAddTorus.mFourier ℓ p.1 * (P.Φ ℓ).toVel hτ p.2 := by
  have h2 : ∀ᵐ p : Cylinder d d ∂(cylinderMeasure d d),
      ((UnitAddTorus.mFourierLp 2 ℓ : Lp ℂ 2 (torusMeasure d)) :
          UnitAddTorus (Fin d) → ℂ) p.1 = UnitAddTorus.mFourier ℓ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (UnitAddTorus.coeFn_mFourierLp 2 ℓ)
  have h3 : ∀ᵐ p : Cylinder d d ∂(cylinderMeasure d d),
      ((P.velLp hτ ℓ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) p.2 = (P.Φ ℓ).toVel hτ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (SchwartzMap.coeFn_toLp ((P.Φ ℓ).toVel hτ) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
  filter_upwards [coeFn_eltTerm hτ P ℓ, h2, h3] with p hp hp2 hp3
  rw [hp, hp2, hp3]

/-- The representative of a finite mode sum, stated for an arbitrary `Finset` so that the
induction is available separately from `Packet.elt`. -/
theorem coeFn_sum_eltTerm (hτ : 0 < τ) (P : Packet d τ) (S : Finset (Fin d → ℤ)) :
    ((∑ ℓ ∈ S, P.eltTerm hτ ℓ : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d]
        fun p => ∑ ℓ ∈ S, UnitAddTorus.mFourier ℓ p.1 * (P.Φ ℓ).toVel hτ p.2 := by
  classical
  induction S using Finset.induction with
  | empty => simpa using Lp.coeFn_zero ℂ 2 (cylinderMeasure d d)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (Lp.coeFn_add _ _).trans ?_
      filter_upwards [ih, coeFn_eltTerm' hτ P a] with p h2 h3
      simp only [Pi.add_apply]
      rw [h2, h3, Finset.sum_insert ha]

/-- **V26.** The packet's element is represented by the honest finite trigonometric sum with
Schwartz velocity coefficients. -/
theorem coeFn_elt (hτ : 0 < τ) (P : Packet d τ) :
    ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d]
        fun p => ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ p.1 * (P.Φ ℓ).toVel hτ p.2 :=
  coeFn_sum_eltTerm hτ P P.S

/-- The a.e.-velocity slice of `Packet.coeFn_elt`, which is the form every coefficient computation
below consumes. -/
theorem ae_slice_coeFn_elt (hτ : 0 < τ) (P : Packet d τ) :
    ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ᵐ x ∂(torusMeasure d),
      ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) (x, v)
        = ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v :=
  ae_slice_of_ae_cylinderMeasure
    (P := fun p : Cylinder d d => ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) p
      = ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ p.1 * (P.Φ ℓ).toVel hτ p.2) (coeFn_elt hτ P)

/-! ## V27 — the workhorse -/

/-- **The Fourier coefficient of a finite trigonometric sum.**

`mFourierCoeff (∑_{ℓ ∈ S} e_ℓ · c_ℓ) k = c_k` if `k ∈ S`, and `0` otherwise. Proved by reading the
finite sum as `Background.torusSynthesis` of the family that is `c` on `S` and `0` off it — which
is absolutely summable because it has finite support — and applying
`Background.mFourierCoeff_torusSynthesis_mul` at `c = 1`.

Regime: every finite `S`, every family `c`, every `k`. No summability hypothesis. -/
theorem mFourierCoeff_finset_sum_mFourier_mul (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => ∑ ℓ ∈ S, UnitAddTorus.mFourier ℓ x * c ℓ) k
      = if k ∈ S then c k else 0 := by
  classical
  set Eh : (Fin d → ℤ) → ℂ := fun l => if l ∈ S then c l else 0 with hEhdef
  have hzero : ∀ l ∉ S, Eh l = 0 := by
    intro l hl
    simp only [hEhdef, if_neg hl]
  have hsummable : Summable fun l : Fin d → ℤ => ‖Eh l‖ := by
    refine summable_of_ne_finset_zero (s := S) ?_
    intro l hl
    rw [hzero l hl, norm_zero]
  have hfun : (fun x : UnitAddTorus (Fin d) => ∑ ℓ ∈ S, UnitAddTorus.mFourier ℓ x * c ℓ)
      = fun x => Background.torusSynthesis Eh x * 1 := by
    funext x
    rw [mul_one, Background.torusSynthesis,
      tsum_eq_sum (s := S) (fun l hl => by rw [hzero l hl, mul_zero])]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [hEhdef, if_pos hl]
  rw [hfun, Background.mFourierCoeff_torusSynthesis_mul hsummable k 1, mul_one]

/-- **V27 — the workhorse of Stage C.** The packet's source-normalized mixed coefficient is its
profile family, **pointwise in `(k, η)`**:

`srcCoeffIntegral d d (P.elt hτ) k η = Φ_k(η)`.

Pointwise, not a.e., is the whole point: `IsMultCoeff`, `IsWeightCoeff` and `IsDtCoeff` are stated
for every `(k, η)`, and an abstractly realized `L²` element gives only an a.e. identity.

Regime: every `d`, every `τ > 0`, every packet, every `k` and every `η`. -/
theorem srcCoeffIntegral_elt (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d (P.elt hτ) k η = (P.Φ k).toSchwartz hτ η := by
  classical
  have hco : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
          * UnitAddTorus.mFourierCoeff
              (fun x => ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) (x, v)) k
        = Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ))) * (P.Φ k).toVel hτ v := by
    filter_upwards [ae_slice_coeFn_elt hτ P] with v hv
    rw [mFourierCoeff_congr_ae hv k, mFourierCoeff_finset_sum_mFourier_mul]
    by_cases hk : k ∈ P.S
    · rw [if_pos hk]
    · rw [if_neg hk, toVel_eq_zero hτ P hk]
      simp
  rw [srcCoeffIntegral_apply, integral_congr_ae hco,
    ← srcFtCLM_apply d ((P.Φ k).toVel hτ) η, GaussProfile.srcFtCLM_toVel]

/-! ## V28 — the fibre -/

/-- **V28.** The packet's `k`-th torus-Fourier fibre is the mode's velocity profile.

⚠️ Register: this and `integrable_fiberCoeff_elt` fire `MATH-P08-Seps-fibre-L1`. -/
theorem fiberCoeff_elt (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ) :
    fiberCoeff (P.elt hτ) k =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))]
      fun v => (P.Φ k).toVel hτ v := by
  classical
  filter_upwards [ae_slice_coeFn_elt hτ P] with v hv
  change UnitAddTorus.mFourierCoeff
      (fun x => ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) (x, v)) k = _
  rw [mFourierCoeff_congr_ae hv k, mFourierCoeff_finset_sum_mFourier_mul]
  by_cases hk : k ∈ P.S
  · rw [if_pos hk]
  · rw [if_neg hk, toVel_eq_zero hτ P hk, SchwartzMap.zero_apply]

/-- **V28, the `L¹` half.** The packet's fibres are integrable, because they are Schwartz.

⚠️ Register: this is the statement whose absence is `MATH-P08-Seps-fibre-L1`. It is proved here
**at packet data only**; for an element produced by an abstract bounded-multiplier realization the
entry stays open. -/
theorem integrable_fiberCoeff_elt (hτ : 0 < τ) (P : Packet d τ) (k : Fin d → ℤ) :
    Integrable (fiberCoeff (P.elt hτ) k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (((P.Φ k).toVel hτ).integrable).congr (fiberCoeff_elt hτ P k).symm

/-! ## V29 — `ass:P08-S` at the packet -/

/-- **V29.** The packet satisfies `ProfileSliceRegular`, i.e. `ass:P08-S` in the shape the
coefficient identities consume. **This one lemma discharges all 24 `hreg*` fields of
`Nonlinear.MainData`.**

The `L¹` bound is uniform in the mode, as `AGENTS.md` requires (`∃ M, ∀ m`, never `∀ m, ∃ M`): the
bound is `∑_{ℓ ∈ S} ∫ ‖(Φ_ℓ)^∨‖`, and every mode's fibre either is one summand of it or is `0`. -/
theorem profileSliceRegular_elt (hτ : 0 < τ) (P : Packet d τ) :
    ProfileSliceRegular d (P.elt hτ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_slice_coeFn_elt hτ P] with v hv
    have hcont : Continuous (fun x : UnitAddTorus (Fin d) =>
        ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v) :=
      continuous_finset_sum _ fun ℓ _ =>
        (UnitAddTorus.mFourier ℓ).continuous.mul continuous_const
    have hsum : Integrable (fun x : UnitAddTorus (Fin d) =>
        ∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v) (torusMeasure d) := by
      refine Integrable.mono' (integrable_const (∑ ℓ ∈ P.S, ‖(P.Φ ℓ).toVel hτ v‖))
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      calc ‖∑ ℓ ∈ P.S, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v‖
          ≤ ∑ ℓ ∈ P.S, ‖UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v‖ :=
            norm_sum_le _ _
        _ = ∑ ℓ ∈ P.S, ‖(P.Φ ℓ).toVel hτ v‖ :=
            Finset.sum_congr rfl fun ℓ _ => by
              rw [norm_mul, Background.norm_mFourier_apply, one_mul]
    refine hsum.congr ?_
    filter_upwards [hv] with x hx
    rw [hx]
  · intro m
    exact integrable_fiberCoeff_elt hτ P m
  · refine ⟨∑ ℓ ∈ P.S, ∫ v : EuclideanSpace ℝ (Fin d), ‖(P.Φ ℓ).toVel hτ v‖, fun m => ?_⟩
    have hM : ∀ ℓ : Fin d → ℤ, (0 : ℝ) ≤ ∫ v : EuclideanSpace ℝ (Fin d), ‖(P.Φ ℓ).toVel hτ v‖ :=
      fun ℓ => integral_nonneg fun v => norm_nonneg _
    have heq : (∫ v : EuclideanSpace ℝ (Fin d), ‖UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) =>
          ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) (x, v)) m‖)
        = ∫ v : EuclideanSpace ℝ (Fin d), ‖(P.Φ m).toVel hτ v‖ := by
      refine integral_congr_ae ?_
      filter_upwards [fiberCoeff_elt hτ P m] with v hv
      exact congrArg norm hv
    rw [heq]
    by_cases hm : m ∈ P.S
    · exact Finset.single_le_sum (f := fun ℓ => ∫ v : EuclideanSpace ℝ (Fin d),
        ‖(P.Φ ℓ).toVel hτ v‖) (fun ℓ _ => hM ℓ) hm
    · rw [toVel_eq_zero hτ P hm]
      simp only [SchwartzMap.zero_apply, norm_zero, integral_zero]
      exact Finset.sum_nonneg fun ℓ _ => hM ℓ

/-! ## V34 — pairing, and the single-mode trap -/

/-- **The second bridge across `cylinderMeasure = (torusMeasure).prod volume`**: two elementary
tensors pair factorwise, and the position factor is `δ_{ℓ,ℓ'}` by torus orthonormality. -/
theorem inner_eltTerm (hτ : 0 < τ) (P Q : Packet d τ) (ℓ ℓ' : Fin d → ℤ) :
    inner ℂ (P.eltTerm hτ ℓ) (Q.eltTerm hτ ℓ')
      = if ℓ = ℓ' then inner ℂ (P.velLp hτ ℓ) (Q.velLp hτ ℓ') else 0 := by
  classical
  have h : inner ℂ (P.eltTerm hτ ℓ) (Q.eltTerm hτ ℓ')
      = inner ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2 ℓ)
            (UnitAddTorus.mFourierLp (d := Fin d) 2 ℓ')
        * inner ℂ (P.velLp hτ ℓ) (Q.velLp hτ ℓ') :=
    ProductL2TensorDensity.inner_tprodL2 _ _ _ _
  by_cases hℓ : ℓ = ℓ'
  · subst hℓ
    have h1 : inner ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2 ℓ)
        (UnitAddTorus.mFourierLp (d := Fin d) 2 ℓ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, UnitAddTorus.orthonormal_mFourier.1 ℓ]
      norm_num
    rw [h, h1, one_mul, if_pos rfl]
  · rw [h, UnitAddTorus.orthonormal_mFourier.2 hℓ, zero_mul, if_neg hℓ]

/-- **V34.** Two packets pair only through the intersection of their mode sets:

`⟪P.elt, Q.elt⟫ = ∑_{ℓ ∈ S ∩ S'} ⟪(Φ_ℓ)^∨, (Ψ_ℓ)^∨⟫`.

⚠️ **This is the lemma that exhibits the single-mode trap.** `L` shifts modes by the field's mode
set `T`, and `0 ∉ T` is forced because `fieldSymbol W ρ 0 = 0`; so if `S` does not meet `S + T`,
every term of `eq:P08-decomp` vanishes by orthogonality and the datum is degenerate. That is the
measured reason the profile mode set is `{0, ±ℓ₀, ±2ℓ₀}` and not `{ℓ₀}`. -/
theorem inner_elt (hτ : 0 < τ) (P Q : Packet d τ) :
    inner ℂ (P.elt hτ) (Q.elt hτ)
      = ∑ ℓ ∈ P.S ∩ Q.S, inner ℂ (P.velLp hτ ℓ) (Q.velLp hτ ℓ) := by
  classical
  rw [elt_eq_sum, elt_eq_sum, sum_inner]
  have hstep : ∀ ℓ ∈ P.S,
      inner ℂ (P.eltTerm hτ ℓ) (∑ ℓ' ∈ Q.S, Q.eltTerm hτ ℓ')
        = if ℓ ∈ Q.S then inner ℂ (P.velLp hτ ℓ) (Q.velLp hτ ℓ) else 0 := by
    intro ℓ _
    rw [inner_sum, Finset.sum_congr rfl fun ℓ' _ => inner_eltTerm hτ P Q ℓ ℓ']
    exact Finset.sum_ite_eq Q.S ℓ fun ℓ' => inner ℂ (P.velLp hτ ℓ) (Q.velLp hτ ℓ')
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- **V34, the nonvanishing half.** A packet with one nonzero velocity profile on its mode set is a
nonzero element of `L²`. -/
theorem elt_ne_zero (hτ : 0 < τ) (P : Packet d τ)
    (h : ∃ ℓ ∈ P.S, (P.Φ ℓ).toVel hτ ≠ 0) : P.elt hτ ≠ 0 := by
  classical
  obtain ⟨ℓ₀, hℓ₀S, hℓ₀⟩ := h
  intro hzero
  have h0 : inner ℂ (P.elt hτ) (P.elt hτ) = (0 : ℂ) := by
    rw [hzero, inner_zero_left]
  rw [inner_elt hτ P P, Finset.inter_self] at h0
  have hterm : ∀ ℓ ∈ P.S, inner ℂ (P.velLp hτ ℓ) (P.velLp hτ ℓ)
      = ((‖P.velLp hτ ℓ‖ ^ 2 : ℝ) : ℂ) := by
    intro ℓ _
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum] at h0
  have hreal : ∑ ℓ ∈ P.S, ‖P.velLp hτ ℓ‖ ^ 2 = 0 := by exact_mod_cast h0
  have hz : ‖P.velLp hτ ℓ₀‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ => by positivity).mp hreal ℓ₀ hℓ₀S
  have hnorm : ‖P.velLp hτ ℓ₀‖ = 0 := by
    nlinarith [norm_nonneg (P.velLp hτ ℓ₀)]
  have hvz : P.velLp hτ ℓ₀ = 0 := norm_eq_zero.mp hnorm
  have hz0 : ((0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero]
  exact hℓ₀ (SchwartzMap.injective_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (by rw [← hz0] at hvz; exact hvz))

end Packet

end

end LandauDamping.Nonlinear.Witness
