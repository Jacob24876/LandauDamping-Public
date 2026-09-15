import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.Packet
import AnalysisBase.HarmonicAnalysis.GaussProfileDeriv
import LandauDamping.Gevrey.Nonlinear.Algebraic.Steps
import LandauDamping.Gevrey.Nonlinear.Commutator

/-!
# P08 Stage C, slice S6 — the closure constructors of a Gaussian packet

`Nonlinear.MainData` is a bundle of ~45 `CylinderL2 d d` objects tied together by naming equations
of four shapes: multiplication of the velocity variable by a monomial `v^γ`, application of a
Fourier multiplier with a temperate symbol (`σ_ε`, `∂^β_η σ_ε`, `i(η − tk)_j`), application of the
Sobolev–Gevrey weight `B`, and the transport `L`. This module closes the packet class of
`Witness/Packet.lean` under the first three, each with the certificate that makes the
corresponding `MainData` field `exact`:

* `Packet.velMul γ` — `coeFn_velMul` is `MainData`'s `hu`/`hw`/`hvaLg`/`hvaSepsLg` verbatim;
* `Packet.mulSymbol μ` — `isMultCoeff_mulSymbol` is `hSepsfg`/`hSepsLg`/`hSepsu`/`hSepsBvaLg`/
  `hSepsLeft`/`hTout`/`hTin`/`hTBLw`/`hTBFw` at `μ := σ_ε` or `∂^β_η σ_ε`;
* `Packet.dt t j` — `isDtCoeff_dt` is the `IsDtCoeff` bundle, at **no** width cost, because
  `dtSymbol` is a temperate multiplier and contributes no chirp;
* `Packet.weight σ lam s` — `isWeightCoeff_weight` is all nine `hB*` fields, **at arbitrary Gevrey
  radius `lam`**, on the whole range `0 ≤ s < 2`.

## Regime

Every `d`, every `τ > 0`, every packet. `Packet.weight` is the one constructor that costs width
(`τ ↦ τ/2`), and it is the only place a parameter restriction appears: `0 ≤ s`, `s < 2`, which is
`AnalysisBase`'s Schwartz-membership range for the weight times a Gaussian. **`σ` and `lam` are
free in both signs** — that is the whole point of the class, and a consumer that finds itself
needing `lam = 0` has taken a wrong turn (register: `MATH-P08-gevrey-schwartz-multiplier`, closed).

## The temperate growth of `∂^β_η σ_ε`

`Packet.mulSymbol` at `μ := sepsDerivSymbol ε β` needs the regularizer symbol's `β`-th derivative to
be a temperate multiplier. That statement **cannot be written in `AnalysisBase`** — it is built from
`CoordSobolev.euclidCoordDerivFamily`, `iteratedCoordDerivX` and `toEuclid`, all of which live here
— so `AnalysisBase`'s `GaussProfile.lean` records it as owed to this repository and lands only its
enabling lemma, `Function.HasTemperateGrowth.lineDeriv`. `hasTemperateGrowth_sepsDerivSymbol` below
is the instantiation: a strong induction on `|β|` that peels one coordinate at a time with
`CoordSobolev.euclidCoordDerivFamily_add_single`, never realizing `β` as a word.

## What is *not* here

`Packet.transport` (the blueprint's V33(d)) and the realness closure of `Packet.Real` under the
constructors (the blueprint's V35) are **not** in this slice; see `## Deferred tasks` on the module
page and the deferral register. Both were recorded rather than stubbed.

⚠️ **Correction, 2026-08-09.**  The sentence above continued "*Both are blocked on infrastructure
the blueprint did not budget*", and that is no longer true of either.  `Packet.transport` and
`Packet.coeFn_transport` landed in `Witness/Transport.lean` at arbitrary real `t`
(`MATH-P08-witness-transport`, **closed**), on the finite-sum algebra of
`Witness/PacketAlgebra.lean` — which is the piece the blueprint really had not budgeted.
The realness closures landed as
`Packet.Real.velMul` and `Packet.Real.weight` in the same file, once `AnalysisBase` supplied
`CylinderFourier.srcFtCLM_conj`; what is still open under `MATH-P08-witness-conj-srcft` is only
survival of `Packet.Real` under `Packet.transport`, which no datum built so far needs.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier InnerProductSpace SchwartzMap

namespace LandauDamping.Nonlinear.Witness

noncomputable section

variable {d : ℕ} {τ : ℝ}

/-! ## V16 — the temperate growth of the regularizer symbol and its `η`-derivatives -/

/-- **One `η`-derivative preserves temperate growth**, on the `ℓ²` frequency carrier.

This is `Function.HasTemperateGrowth.lineDeriv` (`AnalysisBase`, Stage B) read through
`CoordSobolev.euclidCoordDerivX_eq_fderiv`: a function of temperate growth is smooth, hence
differentiable, hence its coordinate derivative *is* the directional Fréchet derivative.

Regime: every `j`, every real normed codomain, every `F` of temperate growth. -/
theorem hasTemperateGrowth_euclidCoordDerivX {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (j : Fin d) {F : EuclideanSpace ℝ (Fin d) → G}
    (hF : Function.HasTemperateGrowth F) :
    Function.HasTemperateGrowth (CoordSobolev.euclidCoordDerivX j F) := by
  have h : CoordSobolev.euclidCoordDerivX j F
      = fun η => fderiv ℝ F η (EuclideanSpace.single j (1 : ℝ)) := by
    funext η
    exact CoordSobolev.euclidCoordDerivX_eq_fderiv j η (hF.1.differentiable (by simp) η)
  rw [h]
  exact hF.lineDeriv _

/-- **Every `∂^β_η` preserves temperate growth**, by induction on `|β|`.

The induction peels one coordinate at a time through
`CoordSobolev.euclidCoordDerivFamily_add_single`; `β` is **never realized as a word**, so the open
register entry `MATH-P07-wordindex` is not touched. `ℕ`-subtraction is handled by producing the
peeled index as `β - Pi.single i 1` only after `β i ≠ 0` is known.

Regime: every `β`, every real normed codomain, every `F` of temperate growth. -/
theorem hasTemperateGrowth_euclidCoordDerivFamily {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : EuclideanSpace ℝ (Fin d) → G}
    (hF : Function.HasTemperateGrowth F) (β : Fin d → ℕ) :
    Function.HasTemperateGrowth (CoordSobolev.euclidCoordDerivFamily F β) := by
  classical
  suffices H : ∀ N : ℕ, ∀ β : Fin d → ℕ, (∑ j, β j) = N →
      Function.HasTemperateGrowth (CoordSobolev.euclidCoordDerivFamily F β) from H _ β rfl
  intro N
  induction N with
  | zero =>
      intro β hβ
      have hβ0 : β = fun _ => 0 := by
        funext j
        exact (Finset.sum_eq_zero_iff.mp hβ) j (Finset.mem_univ j)
      rw [hβ0, CoordSobolev.euclidCoordDerivFamily_zero]
      exact hF
  | succ N ih =>
      intro β hβ
      have hex : ∃ i, β i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [Finset.sum_congr rfl fun j _ => hcon j] at hβ
        simp at hβ
      obtain ⟨i, hi⟩ := hex
      set β' : Fin d → ℕ := fun j => β j - (Pi.single i 1 : Fin d → ℕ) j with hβ'def
      have hadd : β' + Pi.single i 1 = β := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [hβ'def, Pi.add_apply, Pi.single_eq_same]
          omega
        · simp only [hβ'def, Pi.add_apply, Pi.single_eq_of_ne hj]
          omega
      have hsum' : ∑ j, β' j = N := by
        have := congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) hadd
        simp only [Pi.add_apply, Finset.sum_add_distrib] at this
        rw [hβ] at this
        have hone : ∑ j, (Pi.single i 1 : Fin d → ℕ) j = 1 := by
          simp
        omega
      rw [← hadd, CoordSobolev.euclidCoordDerivFamily_add_single β' i hF.1]
      exact hasTemperateGrowth_euclidCoordDerivX i (ih β' hsum')

/-- **The regularizer symbol is a temperate multiplier**, real-valued.

`σ_ε(k, η) = exp(-ε²(1+|k|²)) · exp(-ε²‖η‖²)` exactly, by `mixedBracket_sq`: the mode enters only
through the constant. Regime: every real `ε` (including `ε = 0`, where the symbol is `1`), every
`k`. -/
theorem hasTemperateGrowth_sepsSymbol_real (ε : ℝ) (k : Fin d → ℤ) :
    Function.HasTemperateGrowth
      (fun η : EuclideanSpace ℝ (Fin d) => FieldTrace.sepsSymbol ε k η) := by
  have hb : (fun η : EuclideanSpace ℝ (Fin d) => FieldTrace.sepsSymbol ε k η)
      = fun η : EuclideanSpace ℝ (Fin d) =>
        Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) := by
    funext η
    rw [FieldTrace.sepsSymbol_def, ← Real.exp_add, mixedBracket_sq]
    ring_nf
  rw [hb]
  exact (Function.HasTemperateGrowth.const _).mul
    (GaussianSchwartz.hasTemperateGrowth_gaussian (ε ^ 2) (by positivity))

/-- **V16.** `∂^β_η σ_ε(k, ·)` is a temperate multiplier, real-valued — the Hermite × Gaussian
family of `eq:P08-sigma-chain`, though the proof does not go through the closed form.

Regime: every `d`, every real `ε` (no sign hypothesis — `σ_ε` depends on `ε` only through `ε²`),
every multi-index `β`, every mode `k`. -/
theorem hasTemperateGrowth_sepsDerivSymbol_real (ε : ℝ) (β : Fin d → ℕ) (k : Fin d → ℤ) :
    Function.HasTemperateGrowth
      (fun η : EuclideanSpace ℝ (Fin d) => sepsDerivSymbol ε β k η) :=
  hasTemperateGrowth_euclidCoordDerivFamily (hasTemperateGrowth_sepsSymbol_real ε k) β

/-- **V16, complex-valued**: the shape `GaussProfile.mulTemperate` consumes. -/
theorem hasTemperateGrowth_sepsDerivSymbol (ε : ℝ) (β : Fin d → ℕ) (k : Fin d → ℤ) :
    Function.HasTemperateGrowth
      (fun η : EuclideanSpace ℝ (Fin d) => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) :=
  (hasTemperateGrowth_sepsDerivSymbol_real ε β k).ofReal

/-- The `𝒟ₜ` symbol `i(η − tk)_j` is a temperate multiplier: it is affine in `η`.

Regime: every `t` (no sign condition), every `k`, every component `j`. -/
theorem hasTemperateGrowth_dtSymbol (t : ℝ) (k : Fin d → ℤ) (j : Fin d) :
    Function.HasTemperateGrowth
      (fun η : EuclideanSpace ℝ (Fin d) => dtSymbol t k η j) := by
  have hfun : (fun η : EuclideanSpace ℝ (Fin d) => dtSymbol t k η j)
      = fun η : EuclideanSpace ℝ (Fin d) => Complex.I * ((η j : ℝ) : ℂ)
          - Complex.I * (((t * latticeToEuclidean k j : ℝ)) : ℂ) := by
    funext η
    rw [dtSymbol_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hfun]
  exact ((Function.HasTemperateGrowth.const Complex.I).mul
      (hasTemperateGrowth_coord j)).sub (Function.HasTemperateGrowth.const _)

namespace Packet

/-! ## V33(b) — multiplication by a temperate symbol -/

/-- **The `μ`-multiplier image of a packet**, for an arbitrary temperate mixed symbol `μ`.

The width is unchanged: a temperate multiplier does not move the Gaussian. -/
def mulSymbol (P : Packet d τ)
    (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hμ : ∀ k, Function.HasTemperateGrowth (μ k)) : Packet d τ where
  S := P.S
  Φ := fun k => (P.Φ k).mulTemperate (μ k) (hμ k)
  hsupp := by
    intro k hk
    funext η
    have h0 : (P.Φ k).mu η = 0 := congrFun (P.hsupp k hk) η
    change μ k η * (P.Φ k).mu η = _
    rw [h0, mul_zero]
    rfl

@[simp] theorem mulSymbol_S (P : Packet d τ) (μ) (hμ) :
    (P.mulSymbol μ hμ).S = P.S := rfl

@[simp] theorem mulSymbol_Φ (P : Packet d τ) (μ) (hμ) (k : Fin d → ℤ) :
    (P.mulSymbol μ hμ).Φ k = (P.Φ k).mulTemperate (μ k) (hμ k) := rfl

/-- **V33(b).** The multiplier image has the multiplied coefficient, **pointwise in `(k, η)`**.

This is the certificate that discharges `MainData`'s `hSepsfg`, `hSepsLg`, `hSepsu`,
`hSepsBvaLg`, `hSepsLeft`, `hTout`, `hTin`, `hTBLw` and `hTBFw`, at `μ := σ_ε` and
`μ := ∂^β_η σ_ε`. -/
theorem isMultCoeff_mulSymbol (hτ : 0 < τ) (P : Packet d τ)
    (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hμ : ∀ k, Function.HasTemperateGrowth (μ k)) :
    IsMultCoeff μ (P.elt hτ) ((P.mulSymbol μ hμ).elt hτ) := by
  intro k η
  rw [srcCoeffIntegral_elt hτ (P.mulSymbol μ hμ) k η, srcCoeffIntegral_elt hτ P k η,
    mulSymbol_Φ, GaussProfile.mulTemperate_toSchwartz_apply]

/-! ## V34′ — the `𝒟ₜ` packet -/

/-- **The `𝒟ₜ`-image of a packet in the `j`-th component**: `mulSymbol` at `dtSymbol t · · j`.

**Width-preserving.** `𝒟ₜ` contributes no chirp — `dtSymbol` is a Fourier multiplier, and
`dtSymbol_shift` is what keeps the transported symbol independent of the summation index. -/
def dt (P : Packet d τ) (t : ℝ) (j : Fin d) : Packet d τ :=
  P.mulSymbol (fun k η => dtSymbol t k η j) (fun k => hasTemperateGrowth_dtSymbol t k j)

/-- **V34′.** The `𝒟ₜ` family of a packet satisfies `IsDtCoeff`. -/
theorem isDtCoeff_dt (hτ : 0 < τ) (P : Packet d τ) (t : ℝ) :
    IsDtCoeff t (P.elt hτ) (fun j => (P.dt t j).elt hτ) := by
  intro j k η
  exact isMultCoeff_mulSymbol hτ P (fun k η => dtSymbol t k η j)
    (fun k => hasTemperateGrowth_dtSymbol t k j) k η

/-! ## V33(c) — the Sobolev–Gevrey weight -/

/-- **The `B`-image of a packet**, at the price `τ ↦ τ/2`.

**Arbitrary `σ`, arbitrary Gevrey radius `lam`, on the whole range `0 ≤ s < 2`.** The weight is
*not* a temperate multiplier when `lam ≠ 0`; what is true is that a Gaussian absorbs it
(`AnalysisBase`'s `GaussProfile.weight`, from Stage A's
`hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian`), and half the Gaussian is what pays for
it. -/
def weight (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2) :
    Packet d (τ / 2) where
  S := P.S
  Φ := fun k => (P.Φ k).weight σ lam s hs0 hs2 hτ k
  hsupp := by
    intro k hk
    funext η
    have h0 : (P.Φ k).mu η = 0 := congrFun (P.hsupp k hk) η
    change (P.Φ k).mu η * _ = _
    rw [h0, zero_mul]
    rfl

@[simp] theorem weight_S (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2) :
    (P.weight hτ σ lam s hs0 hs2).S = P.S := rfl

@[simp] theorem weight_Φ (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (k : Fin d → ℤ) :
    (P.weight hτ σ lam s hs0 hs2).Φ k = (P.Φ k).weight σ lam s hs0 hs2 hτ k := rfl

/-- **V33(c).** The weighted packet has the weighted coefficient, **pointwise in `(k, η)`** and at
**arbitrary `lam`**. This is the certificate that discharges all nine `hB*` fields of
`Nonlinear.MainData`. -/
theorem isWeightCoeff_weight (hτ : 0 < τ) (P : Packet d τ) (σ lam s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) :
    IsWeightCoeff σ lam s (P.elt hτ) ((P.weight hτ σ lam s hs0 hs2).elt (half_pos hτ)) := by
  intro k η
  rw [srcCoeffIntegral_elt (half_pos hτ) (P.weight hτ σ lam s hs0 hs2) k η,
    srcCoeffIntegral_elt hτ P k η, weight_Φ]
  exact GaussProfile.weight_toSchwartz_apply σ lam s hs0 hs2 hτ k (P.Φ k) η

/-! ## V33(a) — multiplication by a velocity monomial -/

/-- **The `v^γ`-image of a packet**, at the **same** width.

On the coefficient side this is `∂_η^γ` up to `i^{|γ|}` (`CylinderFourier.srcFtCLM_velMul`), and the
Gaussian class is closed under `∂_η` with no width cost. -/
def velMul (P : Packet d τ) (γ : Fin d → ℕ) : Packet d τ where
  S := P.S
  Φ := fun k => (P.Φ k).monomialMul γ
  hsupp := fun k hk => GaussProfile.monomialMul_mu_eq_zero γ (P.hsupp k hk)

@[simp] theorem velMul_S (P : Packet d τ) (γ : Fin d → ℕ) : (P.velMul γ).S = P.S := rfl

@[simp] theorem velMul_Φ (P : Packet d τ) (γ : Fin d → ℕ) (k : Fin d → ℤ) :
    (P.velMul γ).Φ k = (P.Φ k).monomialMul γ := rfl

/-- The coefficient of the `v^γ`-image, **pointwise in `(k, η)`**: it is the source transform of
`v^γ` times the mode's velocity function, with the clean constant `i^{|γ|}` and no `2π`. -/
theorem srcCoeffIntegral_velMul (hτ : 0 < τ) (P : Packet d τ) (γ : Fin d → ℕ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d ((P.velMul γ).elt hτ) k η
      = srcFtCLM d (velMulCLM γ ((P.Φ k).toVel hτ)) η := by
  rw [srcCoeffIntegral_elt hτ (P.velMul γ) k η, velMul_Φ,
    GaussProfile.srcFtCLM_velMulCLM_toVel_apply]

/-- **V33(a).** The `v^γ`-image of a packet is `v^γ` times the packet, as `L²` classes.

This is `Nonlinear.MainData`'s `hu`, `hw`, `hvaLg` and `hvaSepsLg` verbatim — one lemma at four
instantiations. -/
theorem coeFn_velMul (hτ : 0 < τ) (P : Packet d τ) (γ : Fin d → ℕ) :
    (((P.velMul γ).elt hτ : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d]
        fun p => velocityMonomial γ p.2
          * ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ) p := by
  filter_upwards [coeFn_elt hτ (P.velMul γ), coeFn_elt hτ P] with p h1 h2
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [velMul_Φ, GaussProfile.toVel_monomialMul, velMulCLM_apply]
  change UnitAddTorus.mFourier ℓ p.1 * (velMonomial γ p.2 * (P.Φ ℓ).toVel hτ p.2)
    = velocityMonomial γ p.2 * (UnitAddTorus.mFourier ℓ p.1 * (P.Φ ℓ).toVel hτ p.2)
  have hvm : velocityMonomial γ p.2 = velMonomial γ p.2 := rfl
  rw [hvm]
  ring

/-! ## V35, partial — realness as a predicate -/

/-- **A packet is real** when its mode set is symmetric and its profile family is
conjugate-symmetric: `Φ_{-k}(η) = conj (Φ_k(-η))`.

This is the blueprint's `Packet.real`, and it is a *predicate* rather than two fields of `Packet`
— see `Witness/Packet.lean`'s structure docstring for the measured reason.

⚠️ **Only the `mulSymbol` closure is proved here.** Its survival under `Packet.velMul` and under
the transport is still open; register `MATH-P08-witness-conj-srcft`.

**The step to the realness of the element's lift is no longer blocked, and this docstring used to
say it was.** It needs `(Φ_{-k})^∨ = conj ∘ (Φ_k)^∨`, i.e. the conjugation law
`srcFt(conj ∘ g)(η) = conj (srcFt g (-η))`, which slice S6 measured absent from `AnalysisBase`,
from this repository and from Mathlib. `AnalysisBase` landed it (`srcFtCLM_conj`) while slice S7
was being written, and `Witness/Lift.lean`'s `Packet.toVel_neg_of_real` and
`Packet.ae_im_boxLift_eq_zero` spend it: `MainData`'s `hureal` is discharged at any packet
satisfying this predicate. -/
def Real (P : Packet d τ) : Prop :=
  (∀ k, (-k) ∈ P.S ↔ k ∈ P.S) ∧ ∀ k η, (P.Φ (-k)).mu η = conj ((P.Φ k).mu (-η))

/-- Realness is preserved by multiplication by a conjugate-symmetric temperate symbol — the case
that covers `σ_ε`, `∂^β_η σ_ε` (both real and even in `k`) and the `𝒟ₜ` symbol. -/
theorem Real.mulSymbol {P : Packet d τ} (hP : P.Real)
    {μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hμ : ∀ k, Function.HasTemperateGrowth (μ k))
    (hμconj : ∀ k η, μ (-k) η = conj (μ k (-η))) :
    (P.mulSymbol μ hμ).Real := by
  refine ⟨hP.1, fun k η => ?_⟩
  change μ (-k) η * (P.Φ (-k)).mu η = conj (μ k (-η) * (P.Φ k).mu (-η))
  rw [hμconj k η, hP.2 k η, map_mul]

end Packet

end

end LandauDamping.Nonlinear.Witness
