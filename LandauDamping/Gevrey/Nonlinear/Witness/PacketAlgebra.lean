import Mathlib
import LandauDamping.Gevrey.Nonlinear.Witness.Lift

/-!
# P08 Stage C, slice S11a — finite sums of packets, and the two missing realness closures

Slices S4–S10 close the finite-mode Gaussian packet under everything `Nonlinear.MainData` applies
to a *single* object.  The datum needs two more things that are about *several* objects at once:

* **finite sums.**  `MainData`'s transport equations read `L u = ∑_j 𝓕_j·𝒟ₜ_j u`, a sum over the
  `d` components and, once the field is expanded into its two conjugate modes, over the field's
  mode set as well.  Nothing so far adds two packets.
* **the realness closures** `Packet.Real.velMul` and `Packet.Real.weight`.  `MainData`'s `hureal`
  is stated at `ulift γ`, which at the witness is the lift of `B w_γ = B(v^γ S_ε f)`; so the
  realness of the *base* profile has to survive `Packet.velMul` and `Packet.weight`, and slice S6
  proved it survives only `Packet.mulSymbol`.  Register: `MATH-P08-witness-conj-srcft`, whose
  remaining clause this discharges.

## The realness closures go through the two sides of the transform

`Packet.Real` is a statement about the *symbols* `Φ_k`.  `Packet.weight` acts on the symbol side,
so its closure is read there (`real_of_toSchwartz`); `Packet.velMul` acts on the *velocity* side,
where multiplication by the real monomial `v^γ` visibly commutes with conjugation, so its closure
is read there (`real_of_toVel`) and crossed back with `AnalysisBase`'s `srcFtCLM_conj`.  Both
crossings are equivalences, which is why this module states the two `real_of_…` converses and not
just the forward directions slice S7 needed.

## Regime

Every `d`, every `τ > 0`, every finite index type.  No positivity, no sign hypothesis on `σ` or on
the Gevrey radius; the weight closure inherits only `0 ≤ s < 2`, which is `AnalysisBase`'s
Schwartz-membership range.
-/

open MeasureTheory CylinderFourier
open scoped ComplexConjugate CylinderFourier InnerProductSpace SchwartzMap

noncomputable section

namespace CylinderFourier

variable {n : ℕ} {τ : ℝ}

/-- Temperate growth is preserved by a finite sum. -/
theorem hasTemperateGrowth_finsetSum {ι : Type*} (I : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : ∀ i, Function.HasTemperateGrowth (f i)) :
    Function.HasTemperateGrowth (fun η => ∑ i ∈ I, f i η) := by
  classical
  induction I using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact Function.HasTemperateGrowth.const (0 : ℂ)
  | @insert a s ha ih =>
      have h : (fun η : EuclideanSpace ℝ (Fin n) => ∑ i ∈ insert a s, f i η)
          = fun η => f a η + ∑ i ∈ s, f i η := funext fun η => Finset.sum_insert ha
      rw [h]
      exact (hf a).add ih

namespace GaussProfile

/-! ## Finite sums of Gaussian profiles -/

/-- **A finite sum of Gaussian profiles**, at the common width `τ`. -/
def finsetSum {ι : Type*} (I : Finset ι) (Q : ι → GaussProfile n τ) : GaussProfile n τ where
  mu := fun η => ∑ i ∈ I, (Q i).mu η
  hmu := hasTemperateGrowth_finsetSum I (fun i => (Q i).mu) fun i => (Q i).hmu

@[simp] theorem finsetSum_mu_apply {ι : Type*} (I : Finset ι) (Q : ι → GaussProfile n τ)
    (η : EuclideanSpace ℝ (Fin n)) :
    (finsetSum I Q).mu η = ∑ i ∈ I, (Q i).mu η := rfl

/-- The Schwartz map of a finite sum of profiles is the finite sum of their Schwartz maps,
pointwise. -/
theorem finsetSum_toSchwartz_apply (hτ : 0 < τ) {ι : Type*} (I : Finset ι)
    (Q : ι → GaussProfile n τ) (η : EuclideanSpace ℝ (Fin n)) :
    (finsetSum I Q).toSchwartz hτ η = ∑ i ∈ I, (Q i).toSchwartz hτ η := by
  rw [toSchwartz_apply, finsetSum_mu_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (toSchwartz_apply hτ (Q i) η).symm

/-- The velocity function of a constant multiple of a profile. -/
theorem toVel_constMul (hτ : 0 < τ) (c : ℂ) (P : GaussProfile n τ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (P.constMul c).toVel hτ v = c * P.toVel hτ v := by
  rw [GaussProfile.toVel, GaussProfile.toVel, constMul_toSchwartz, map_smul,
    SchwartzMap.smul_apply, smul_eq_mul]

/-- A profile whose symbol splits as a sum has a velocity function that splits the same way. -/
theorem toVel_of_mu_add {A B C : GaussProfile n τ} (hτ : 0 < τ)
    (h : ∀ η, A.mu η = B.mu η + C.mu η) (v : EuclideanSpace ℝ (Fin n)) :
    A.toVel hτ v = B.toVel hτ v + C.toVel hτ v := by
  have hS : A.toSchwartz hτ = B.toSchwartz hτ + C.toSchwartz hτ := by
    ext η
    rw [SchwartzMap.add_apply, toSchwartz_apply, toSchwartz_apply, toSchwartz_apply, h]
    ring
  rw [GaussProfile.toVel, GaussProfile.toVel, GaussProfile.toVel, hS, map_add,
    SchwartzMap.add_apply]

/-- A profile with the zero symbol has the zero velocity function. -/
theorem toVel_of_mu_eq_zero {A : GaussProfile n τ} (hτ : 0 < τ) (h : ∀ η, A.mu η = 0)
    (v : EuclideanSpace ℝ (Fin n)) : A.toVel hτ v = 0 := by
  have hS : A.toSchwartz hτ = 0 := by
    ext η
    rw [toSchwartz_apply, h, zero_mul, SchwartzMap.zero_apply]
  rw [GaussProfile.toVel, hS, map_zero, SchwartzMap.zero_apply]

/-- The velocity function of a finite sum of profiles is the finite sum of their velocity
functions. -/
theorem toVel_finsetSum (hτ : 0 < τ) {ι : Type*} (I : Finset ι) (Q : ι → GaussProfile n τ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (finsetSum I Q).toVel hτ v = ∑ i ∈ I, (Q i).toVel hτ v := by
  classical
  induction I using Finset.induction with
  | empty =>
      rw [toVel_of_mu_eq_zero hτ (fun η => by simp) v, Finset.sum_empty]
  | @insert a s ha ih =>
      rw [toVel_of_mu_add (A := finsetSum (insert a s) Q) (B := Q a) (C := finsetSum s Q) hτ
          (fun η => by simp only [finsetSum_mu_apply]; exact Finset.sum_insert ha) v,
        ih, Finset.sum_insert ha]

/-- Two profiles with the same symbol are the same profile: the growth field is a `Prop`. -/
theorem ext_mu {A B : GaussProfile n τ} (h : A.mu = B.mu) : A = B := by
  obtain ⟨a, ha⟩ := A
  obtain ⟨b, hb⟩ := B
  simp only at h
  subst h
  rfl

end GaussProfile

/-! ## The mixed bracket and the weight are invariant under negating *both* arguments -/

/-- The mixed bracket depends on its arguments only through their norms, so negating the mode is
the same as negating the frequency. -/
theorem mixedBracket_neg_left {d : ℕ} (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    mixedBracket (-k) η = mixedBracket k (-η) := by
  simp only [mixedBracket, latticeNorm, latticeToEuclidean_neg, norm_neg]

/-- **The Sobolev–Gevrey weight is symmetric under negating the mode against the frequency**:
`W(-k, η) = W(k, -η)`.  This is what carries a packet's conjugate symmetry through
`Packet.weight`.  Regime: every real `σ`, `lam`, `s`; no sign hypothesis. -/
theorem sobolevGevreyWeight_neg_left {d : ℕ} (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ lam s (-k) η = sobolevGevreyWeight σ lam s k (-η) := by
  simp only [sobolevGevreyWeight, mixedBracket_neg_left]

/-- The velocity monomial is real-valued, hence fixed by conjugation. -/
theorem conj_velMonomial (γ : Fin n → ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    conj (velMonomial γ v) = velMonomial γ v := by
  simp only [velMonomial, map_prod, map_pow, Complex.conj_ofReal]

end CylinderFourier

namespace LandauDamping.Nonlinear.Witness

variable {d : ℕ} {τ : ℝ}

namespace Packet

/-! ## Reading a packet's element against a larger mode set -/

/-- The packet's representative, written over **any** finite mode set containing its own: the
modes outside carry the zero profile, so they contribute nothing.  This is what lets several
packets with different mode sets be added termwise. -/
theorem coeFn_elt_of_subset (hτ : 0 < τ) (P : Packet d τ) {T : Finset (Fin d → ℤ)}
    (h : P.S ⊆ T) :
    ((P.elt hτ : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d]
        fun p => ∑ ℓ ∈ T, UnitAddTorus.mFourier ℓ p.1 * (P.Φ ℓ).toVel hτ p.2 := by
  filter_upwards [coeFn_elt hτ P] with p hp
  rw [hp]
  refine Finset.sum_subset (f := fun ℓ : Fin d → ℤ =>
    UnitAddTorus.mFourier ℓ p.1 * (P.Φ ℓ).toVel hτ p.2) h fun ℓ _ hℓ => ?_
  change UnitAddTorus.mFourier ℓ p.1 * (P.Φ ℓ).toVel hτ p.2 = 0
  rw [toVel_eq_zero hτ P hℓ, SchwartzMap.zero_apply, mul_zero]

/-- The representative of a finite sum of `L²` classes is the finite sum of their
representatives. -/
theorem coeFn_finset_sum {ι : Type*} (F : ι → CylinderL2 d d) (f : ι → Cylinder d d → ℂ)
    (h : ∀ i, (F i : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] f i) (I : Finset ι) :
    ((∑ i ∈ I, F i : CylinderL2 d d) : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => ∑ i ∈ I, f i p := by
  classical
  induction I using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℂ 2 (cylinderMeasure d d)).trans
        (Filter.Eventually.of_forall fun _ => rfl)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (Lp.coeFn_add _ _).trans ?_
      filter_upwards [ih, h a] with p h2 h3
      simp only [Pi.add_apply]
      rw [h2, h3, Finset.sum_insert ha]

/-! ## Finite sums of packets -/

/-- **A finite sum of packets** at a common width: the mode sets are united and the profile
families added. -/
def sum {ι : Type*} (I : Finset ι) (Q : ι → Packet d τ) : Packet d τ where
  S := I.biUnion fun i => (Q i).S
  Φ := fun k => GaussProfile.finsetSum I fun i => (Q i).Φ k
  hsupp := by
    intro k hk
    funext η
    have hz : ∀ i ∈ I, ((Q i).Φ k).mu η = 0 := fun i hi =>
      congrFun ((Q i).hsupp k fun hmem => hk (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)) η
    change (∑ i ∈ I, ((Q i).Φ k).mu η) = (0 : EuclideanSpace ℝ (Fin d) → ℂ) η
    rw [Finset.sum_eq_zero hz]
    rfl

@[simp] theorem sum_S {ι : Type*} (I : Finset ι) (Q : ι → Packet d τ) :
    (Packet.sum I Q).S = I.biUnion fun i => (Q i).S := rfl

@[simp] theorem sum_Φ {ι : Type*} (I : Finset ι) (Q : ι → Packet d τ) (k : Fin d → ℤ) :
    (Packet.sum I Q).Φ k = GaussProfile.finsetSum I fun i => (Q i).Φ k := rfl

/-- **The defining certificate of `Packet.sum`**: its element is the sum of the elements. -/
theorem elt_sum (hτ : 0 < τ) {ι : Type*} (I : Finset ι) (Q : ι → Packet d τ) :
    (Packet.sum I Q).elt hτ = ∑ i ∈ I, (Q i).elt hτ := by
  classical
  have hsub : ∀ i ∈ I, (Q i).S ⊆ (Packet.sum I Q).S := fun i hi ℓ hℓ =>
    Finset.mem_biUnion.mpr ⟨i, hi, hℓ⟩
  refine MeasureTheory.Lp.ext ?_
  have hL := coeFn_elt hτ (Packet.sum I Q)
  have hR := coeFn_finset_sum (fun i => (Q i).elt hτ)
    (fun i p => ∑ ℓ ∈ (Q i).S, UnitAddTorus.mFourier ℓ p.1 * ((Q i).Φ ℓ).toVel hτ p.2)
    (fun i => coeFn_elt hτ (Q i)) I
  filter_upwards [hL, hR] with p h1 h2
  have hstep : ∀ i ∈ I,
      (∑ ℓ ∈ (Q i).S, UnitAddTorus.mFourier ℓ p.1 * ((Q i).Φ ℓ).toVel hτ p.2)
        = ∑ ℓ ∈ (Packet.sum I Q).S,
            UnitAddTorus.mFourier ℓ p.1 * ((Q i).Φ ℓ).toVel hτ p.2 := by
    intro i hi
    refine Finset.sum_subset (hsub i hi) fun ℓ _ hℓ => ?_
    rw [toVel_eq_zero hτ (Q i) hℓ, SchwartzMap.zero_apply, mul_zero]
  have key : (∑ i ∈ I, ∑ ℓ ∈ (Q i).S,
        UnitAddTorus.mFourier ℓ p.1 * ((Q i).Φ ℓ).toVel hτ p.2)
      = ∑ ℓ ∈ (Packet.sum I Q).S,
          UnitAddTorus.mFourier ℓ p.1 * ((Packet.sum I Q).Φ ℓ).toVel hτ p.2 := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ => by
      rw [sum_Φ, GaussProfile.toVel_finsetSum, Finset.mul_sum]
  rw [h1, h2, key]

/-- The packet's lift, written over any finite mode set containing its own. -/
theorem lift_eq_sum_of_subset (hτ : 0 < τ) (P : Packet d τ) {T : Finset (Fin d → ℤ)}
    (h : P.S ⊆ T) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    P.lift hτ x v = ∑ ℓ ∈ T, UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v := by
  rw [lift_apply]
  refine Finset.sum_subset (f := fun ℓ : Fin d → ℤ =>
    UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v) h fun ℓ _ hℓ => ?_
  change UnitAddTorus.mFourier ℓ x * (P.Φ ℓ).toVel hτ v = 0
  rw [toVel_eq_zero hτ P hℓ, SchwartzMap.zero_apply, mul_zero]

/-- **`Packet.sum` at the lift level**, which is the form the pointwise drift identities need. -/
theorem lift_sum (hτ : 0 < τ) {ι : Type*} (I : Finset ι) (Q : ι → Packet d τ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (Packet.sum I Q).lift hτ x v = ∑ i ∈ I, (Q i).lift hτ x v := by
  classical
  have hsub : ∀ i ∈ I, (Q i).S ⊆ (Packet.sum I Q).S := fun i hi ℓ hℓ =>
    Finset.mem_biUnion.mpr ⟨i, hi, hℓ⟩
  have key : (∑ i ∈ I, (Q i).lift hτ x v)
      = ∑ ℓ ∈ (Packet.sum I Q).S,
          UnitAddTorus.mFourier ℓ x * ((Packet.sum I Q).Φ ℓ).toVel hτ v := by
    rw [Finset.sum_congr rfl fun i hi => lift_eq_sum_of_subset hτ (Q i) (hsub i hi) x v,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ => by
      rw [sum_Φ, GaussProfile.toVel_finsetSum, Finset.mul_sum]
  rw [key, lift_apply]

/-! ## Constant multiples -/

/-- Two packets with the same mode set and the same profile family are the same packet. -/
theorem ext' {P Q : Packet d τ} (hS : P.S = Q.S) (hΦ : ∀ k, P.Φ k = Q.Φ k) : P = Q := by
  obtain ⟨S₁, Φ₁, h₁⟩ := P
  obtain ⟨S₂, Φ₂, h₂⟩ := Q
  simp only at hS hΦ
  subst hS
  have hf : Φ₁ = Φ₂ := funext hΦ
  subst hf
  rfl

/-- **A constant multiple of a packet**, at the same width: the multiplier image at the constant
symbol.  This is what carries the forced `(2π)^{-d/2}` of `eq:P08-topgone` onto the lift without
leaving the packet class. -/
def constMul (P : Packet d τ) (c : ℂ) : Packet d τ :=
  P.mulSymbol (fun _ _ => c) fun _ => Function.HasTemperateGrowth.const c

@[simp] theorem constMul_S (P : Packet d τ) (c : ℂ) : (P.constMul c).S = P.S := rfl

@[simp] theorem constMul_Φ (P : Packet d τ) (c : ℂ) (k : Fin d → ℤ) :
    (P.constMul c).Φ k = (P.Φ k).constMul c := rfl

/-- A constant multiple commutes with every multiplier image. -/
theorem mulSymbol_constMul (P : Packet d τ) (c : ℂ)
    (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hμ : ∀ k, Function.HasTemperateGrowth (μ k)) :
    (P.constMul c).mulSymbol μ hμ = (P.mulSymbol μ hμ).constMul c := by
  refine ext' rfl fun k => GaussProfile.ext_mu (funext fun η => ?_)
  change μ k η * (c * (P.Φ k).mu η) = c * (μ k η * (P.Φ k).mu η)
  ring

/-- A constant multiple commutes with `𝒟ₜ`. -/
theorem dt_constMul (P : Packet d τ) (c : ℂ) (t : ℝ) (j : Fin d) :
    (P.constMul c).dt t j = (P.dt t j).constMul c :=
  mulSymbol_constMul P c _ _

/-- The lift of a constant multiple. -/
theorem lift_constMul (hτ : 0 < τ) (P : Packet d τ) (c : ℂ) :
    (P.constMul c).lift hτ = fun x v => c * P.lift hτ x v := by
  funext x v
  rw [lift_apply, lift_apply, constMul_S, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by
    rw [constMul_Φ, GaussProfile.toVel_constMul]
    ring

/-- **The defining certificate of `Packet.constMul`**: its element is the scalar multiple. -/
theorem elt_constMul (hτ : 0 < τ) (P : Packet d τ) (c : ℂ) :
    (P.constMul c).elt hτ = c • P.elt hτ := by
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [coeFn_elt hτ (P.constMul c), coeFn_elt hτ P,
    MeasureTheory.Lp.coeFn_smul c (P.elt hτ)] with p h1 h2 h3
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, constMul_S, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by
    rw [constMul_Φ, GaussProfile.toVel_constMul]
    ring

/-! ## The two missing realness closures -/

/-- Realness read on the profiles' Schwartz maps rather than on their symbols: the Gaussian factor
is real and even, so it passes through conjugation untouched. -/
theorem toSchwartz_neg_of_real {P : Packet d τ} (hτ : 0 < τ) (hP : P.Real) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    (P.Φ (-k)).toSchwartz hτ η = conj ((P.Φ k).toSchwartz hτ (-η)) := by
  rw [GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply, hP.2 k η, map_mul,
    Complex.conj_ofReal, norm_neg]

/-- The converse of `toSchwartz_neg_of_real`: the Gaussian factor is nonzero, so the symbol-level
symmetry can be read back off the Schwartz-map-level one. -/
theorem real_of_toSchwartz {P : Packet d τ} (hτ : 0 < τ) (hS : ∀ k, (-k) ∈ P.S ↔ k ∈ P.S)
    (h : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      (P.Φ (-k)).toSchwartz hτ η = conj ((P.Φ k).toSchwartz hτ (-η))) : P.Real := by
  refine ⟨hS, fun k η => ?_⟩
  have hk := h k η
  rw [GaussProfile.toSchwartz_apply, GaussProfile.toSchwartz_apply, map_mul,
    Complex.conj_ofReal, norm_neg] at hk
  have hne : ((Real.exp (-τ * ‖η‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact Real.exp_ne_zero _
  exact mul_right_cancel₀ hne hk

/-- **Realness, read on the velocity side.**  The transform is crossed by `AnalysisBase`'s
`srcFtCLM_conj`; this is the converse of slice S7's `toVel_neg_of_real`, and it is what makes the
`Packet.velMul` closure a one-liner rather than a fold through the multi-index derivative. -/
theorem real_of_toVel {P : Packet d τ} (hτ : 0 < τ) (hS : ∀ k, (-k) ∈ P.S ↔ k ∈ P.S)
    (h : ∀ (k : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)),
      (P.Φ (-k)).toVel hτ v = conj ((P.Φ k).toVel hτ v)) : P.Real := by
  refine real_of_toSchwartz hτ hS fun k η => ?_
  have hfun : (P.Φ (-k)).toVel hτ = conjCLM d ((P.Φ k).toVel hτ) := by
    ext v
    rw [conjCLM_apply, h k v]
  rw [← GaussProfile.srcFtCLM_toVel hτ (P.Φ (-k)), hfun, srcFtCLM_conj,
    GaussProfile.srcFtCLM_toVel]

/-- **Realness survives multiplication by a velocity monomial** — the first of the two closures
`MATH-P08-witness-conj-srcft` still owed.  On the velocity side the monomial `v^γ` is real, so it
commutes with conjugation and nothing has to be pushed through the multi-index derivative. -/
theorem Real.velMul {P : Packet d τ} (hτ : 0 < τ) (hP : P.Real) (γ : Fin d → ℕ) :
    (P.velMul γ).Real := by
  refine real_of_toVel hτ hP.1 fun k v => ?_
  rw [velMul_Φ, velMul_Φ, GaussProfile.toVel_monomialMul, GaussProfile.toVel_monomialMul,
    velMulCLM_apply, velMulCLM_apply, toVel_neg_of_real hτ hP k v, map_mul, conj_velMonomial]

/-- **Realness survives the Sobolev–Gevrey weight** — the second of the two closures.  The weight
is real and satisfies `W(-k, η) = W(k, -η)`, which is exactly the symmetry a conjugate-symmetric
profile family needs.  Regime: arbitrary `σ` and arbitrary Gevrey radius, on `0 ≤ s < 2`. -/
theorem Real.weight {P : Packet d τ} (hτ : 0 < τ) (hP : P.Real) (σ lam s : ℝ)
    (hs0 : 0 ≤ s) (hs2 : s < 2) : (P.weight hτ σ lam s hs0 hs2).Real := by
  refine real_of_toSchwartz (half_pos hτ) hP.1 fun k η => ?_
  rw [weight_Φ, weight_Φ, GaussProfile.weight_toSchwartz_apply,
    GaussProfile.weight_toSchwartz_apply, toSchwartz_neg_of_real hτ hP k η, map_mul,
    Complex.conj_ofReal, sobolevGevreyWeight_neg_left]

/-- Realness survives multiplication by a **real** constant. -/
theorem Real.constMul {P : Packet d τ} (hP : P.Real) {c : ℂ} (hc : conj c = c) :
    (P.constMul c).Real :=
  hP.mulSymbol _ fun _ _ => hc.symm

end Packet

end LandauDamping.Nonlinear.Witness

end
