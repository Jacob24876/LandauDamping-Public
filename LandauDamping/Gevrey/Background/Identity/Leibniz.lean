import Mathlib
import LandauDamping.Base.CoordSobolev.Leibniz
import LandauDamping.Base.CoordSobolev.WordDeriv
import LandauDamping.Gevrey.Background.Identity

/-!
# `eq:P07-leibniz` on the frequency space: discharging `hLeibniz`

`Gevrey/Background/Identity.lean` proves `lem:P07-identity` with one hypothesis it could not
discharge: `hLeibniz`, the assertion that `phiOf g α` **is** `∂^α_ξ(iξ\widehat{f^0})` read through
`iteratedFDeriv ℝ N` on a word of coordinate directions. This module discharges it.

## What was in the way, and what actually fixed it

The register entry `MATH-P07-normseam` diagnosed the obstruction as the sup-norm / `ℓ²` seam:
`eq:P07-leibniz` is proved (`CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul`) over
`Geometry.X d = Fin d → ℝ` with Mathlib's Pi **sup** norm, while the frequency variable is
`EuclideanSpace ℝ (Fin d)` with the **ℓ²** norm.

**That diagnosis was right but incomplete, and the incomplete half is the expensive one.** The norm
seam costs a single Mathlib rewrite (`CoordSobolev.iteratedFDeriv_comp_toEuclid`, built on
`ContinuousLinearMap.iteratedFDeriv_comp_right`): the two carriers are the *same type* with
equivalent norms, so the change of norm is a continuous linear equivalence, not a change of space.
What the entry did not name is a **second** ingredient: `hLeibniz` differentiates along a *word*
`jw : Fin N → Fin d`, while `phiOf` is indexed by a *multi-index*, so the two can only be identified
up to a permutation of the differentiation order — Clairaut. That is
`CoordSobolev.wordCoordDerivX_eq_iteratedCoordDerivX`, and it is the step that forces
`ContDiff ℝ ∞`: the repo's commutation chain (`PullbackField/ChainRule.lean`) is stated at `∞`, and
**Mathlib has permutation symmetry of `iteratedFDeriv` only for analytic functions**.

## The residue, stated exactly

`hLeibniz` is gone. In its place `coeff_background_forcing_deriv` carries
`hsm : ContDiff ℝ ∞ (srcFourier f0)`, and `g` is no longer a free argument: it is
`coordDerivFamily (srcFourier f0)`, the genuine multi-index derivative family of
`\widehat{f^0}`. So the *identity* is now proved rather than assumed, and what remains is a
**regularity hypothesis**: the source's `ass:P07-f0`(F0a) gives `\widehat{f^0} ∈ C^m`, and `C^∞` is
strictly stronger. It is satisfied by every equilibrium anyone computes with — a Maxwellian's
transform is entire — but it is not what the source assumes, and the register records the
finite-order Clairaut chain that would remove it.
-/

namespace LandauDamping.Background

open CylinderFourier MeasureTheory Geometry CoordSobolev
open scoped ContDiff

variable {d : ℕ}

/-! ## The derivative family of a function on the frequency space -/

/-- **The multi-index derivative family of `F`,** `β ↦ ∂^β_ξ F`, defined by reading `F` on the
sup-normed carrier through the change of norm `CoordSobolev.toEuclid` and applying the repo's
multi-index coordinate derivative there.

Regime: every `F`, `β`, `ξ`. **Total and junk-tolerant** (`iteratedCoordDerivX` is), so nothing here
asserts smoothness; `leibniz_srcFourier` supplies it where it matters.

This is the `g` that `phiOf` was always meant to be fed: `coordDerivFamily (srcFourier f0)` is
`∂^β_ξ\widehat{f^0}`, so `phiOf (coordDerivFamily (srcFourier f0)) α` **is** `Φ_α` of
`eq:P07-identity` rather than a formula that happens to have its shape. -/
noncomputable def coordDerivFamily (F : EuclideanSpace ℝ (Fin d) → ℂ) (β : Fin d → ℕ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun ξ => iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ξ)

theorem coordDerivFamily_apply (F : EuclideanSpace ℝ (Fin d) → ℂ) (β : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    coordDerivFamily F β ξ
      = iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap) ((toEuclid d).symm ξ) :=
  rfl

/-- The coordinate projection of the `ℓ²` frequency space is `C^∞`: it is a continuous linear
map. -/
theorem contDiff_euclid_coord (j : Fin d) :
    ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin d) => (ζ j : ℝ)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).contDiff

/-- The coordinate-weighted field is `C^∞` when the field is. -/
theorem contDiff_euclid_coord_smul {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : ContDiff ℝ ∞ F)
    (j : Fin d) : ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin d) => (ζ j : ℝ) • F ζ) :=
  (contDiff_euclid_coord j).smul hF

/-- The derivative family of a `C^∞` field is continuous, hence measurable — which is what
`thetaAlphaSq_le` needs of the family it is fed. Regime: `ContDiff ℝ ∞ F`; every `β`. -/
theorem continuous_coordDerivFamily {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : ContDiff ℝ ∞ F)
    (β : Fin d → ℕ) : Continuous (coordDerivFamily F β) :=
  ((FieldTrace.contDiff_iteratedCoordDerivX β
    (CoordSobolev.contDiff_comp_toEuclid hF)).continuous).comp
      (toEuclid d).symm.continuous

/-- Measurability of the derivative family, in the shape `thetaAlphaSq_le`'s `hmeas` asks for. -/
theorem aestronglyMeasurable_coordDerivFamily {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : ContDiff ℝ ∞ F) (β : Fin d → ℕ) :
    MeasureTheory.AEStronglyMeasurable (coordDerivFamily F β)
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :=
  (continuous_coordDerivFamily hF β).aestronglyMeasurable

/-! ## `eq:P07-leibniz` on the frequency space -/

/-- **`eq:P07-leibniz`, on the `ℓ²` frequency space and in the word spelling.** For `C^∞` `F`,

`∂^{jw}_ξ (i ξ_j F) = i (ξ_j ∂^α_ξ F + α_j ∂^{α-e_j}_ξ F) = Φ_α(ξ)_j`,

with `∂^{jw}_ξ` spelled as `iteratedFDeriv ℝ N` tested on the word's coordinate directions and `α`
the word's coordinate-multiplicity vector — the same spelling and the same `hα` as
`calculus_deriv_fourier_multiIndex`.

**This is exactly the hypothesis `hLeibniz` of `srcFourier_velocityWeightedGrad` and
`coeff_background_forcing`, at `g := coordDerivFamily F`.**

Regime: `ContDiff ℝ ∞ F`; every `N`, word `jw`, multiplicity vector `α`, `j`, `ξ`. The smoothness is
forced by the Clairaut half of the bridge, not by the norm change — see the module docstring.

Proof: pull the constant `i` out (`iteratedFDeriv_const_smul_apply'`), transport the remaining
`ξ_j F` across the change of norm and from the word to the multi-index
(`CoordSobolev.iteratedFDeriv_euclid_eq_iteratedCoordDerivX`), and apply the sup-norm Leibniz rule
`CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul`. -/
theorem leibniz_srcFourier {N : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF : ContDiff ℝ ∞ F)
    (jw : Fin N → Fin d) (α : Fin d → ℕ)
    (hα : ∀ k, (Finset.univ.filter fun i => jw i = k).card = α k) (j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ N
        (fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I * ((ζ j : ℝ) : ℂ) * F ζ) ξ
        (fun i => EuclideanSpace.single (jw i) (1 : ℝ))
      = phiOf (coordDerivFamily F) α ξ j := by
  classical
  set x : X d := (toEuclid d).symm ξ with hx
  have hxξ : toEuclid d x = ξ := (toEuclid d).apply_symm_apply ξ
  -- Step A: the integrand is `i • (ξ_j • F)`
  have hfun : (fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I * ((ζ j : ℝ) : ℂ) * F ζ)
      = fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I • ((ζ j : ℝ) • F ζ) := by
    funext ζ
    rw [smul_eq_mul, Complex.real_smul, mul_assoc]
  -- Step B: pull the constant out of the iterated derivative
  have hsmul : ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin d) => (ζ j : ℝ) • F ζ) :=
    contDiff_euclid_coord_smul hF j
  have hpull : iteratedFDeriv ℝ N
        (fun ζ : EuclideanSpace ℝ (Fin d) => Complex.I • ((ζ j : ℝ) • F ζ)) ξ
      = Complex.I • iteratedFDeriv ℝ N
        (fun ζ : EuclideanSpace ℝ (Fin d) => (ζ j : ℝ) • F ζ) ξ :=
    iteratedFDeriv_const_smul_apply' (hsmul.of_le (by exact_mod_cast le_top)).contDiffAt
  -- Step C: transport across the norm and from the word to the multi-index
  have htrans := CoordSobolev.iteratedFDeriv_euclid_eq_iteratedCoordDerivX
    (fun ζ : EuclideanSpace ℝ (Fin d) => (ζ j : ℝ) • F ζ) hsmul jw α hα x
  rw [hxξ] at htrans
  -- Step D+E: `eq:P07-leibniz` on the sup-normed carrier, at the transported integrand.
  -- Stated here rather than rewritten in: the real scalar action on `ℂ` reaches the two sides by
  -- different instance paths, which are defeq but not syntactically equal, so `exact` closes what
  -- `rw` cannot (AGENTS.md records this measured hazard).
  have hstep : iteratedCoordDerivX α
        ((fun ζ : EuclideanSpace ℝ (Fin d) => (ζ j : ℝ) • F ζ)
          ∘ (toEuclid d).toContinuousLinearMap) x
      = x j • iteratedCoordDerivX α (F ∘ (toEuclid d).toContinuousLinearMap) x
          + (α j : ℝ) • iteratedCoordDerivX (α - Pi.single j 1)
              (F ∘ (toEuclid d).toContinuousLinearMap) x := by
    have h := congrFun (CoordSobolev.leibniz_iteratedCoordDerivX_coord_smul α j
      (CoordSobolev.contDiff_comp_toEuclid (F := F) hF)) x
    exact h
  -- assemble
  rw [hfun, hpull, ContinuousMultilinearMap.smul_apply, htrans, hstep,
    phiOf_apply, coordDerivFamily_apply, coordDerivFamily_apply]
  simp only [smul_eq_mul, Complex.real_smul, hx,
    CoordSobolev.toEuclid_symm_apply_coord]
  push_cast
  ring

/-! ## `lem:P07-identity` with `hLeibniz` discharged -/

/-- **Step 3 of `lem:P07-identity`, with `eq:P07-leibniz` proved rather than assumed.**

`srcFourier (v^α ∂_{v_j}f⁰) ξ = i^N Φ_α(ξ)_j`, with
`Φ_α = phiOf (coordDerivFamily (srcFourier f0)) α` the genuine derivative family.

Regime: that of `srcFourier_velocityWeightedGrad`, with `hLeibniz` replaced by
`hsm : ContDiff ℝ ∞ (srcFourier f0)` and `hα` (that `α` is the word's multiplicity vector). -/
theorem srcFourier_velocityWeightedGrad_deriv {N : ℕ} (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (hsm : ContDiff ℝ ∞ (srcFourier f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ)
    (hα : ∀ k, (Finset.univ.filter fun i => jw i = k).card = α k) (j : Fin d)
    (hgrad : ∀ n : ℕ, n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    srcFourier (velocityWeightedGrad jw f0 j) ξ
      = Complex.I ^ N * phiOf (coordDerivFamily (srcFourier f0)) α ξ j :=
  srcFourier_velocityWeightedGrad f0 hf0 hdiff hf0' jw α (coordDerivFamily (srcFourier f0)) j
    hgrad hgradmeas (leibniz_srcFourier hsm jw α hα j) ξ

/-- **`lem:P07-identity` / `eq:P07-identity`, with `eq:P07-leibniz` proved rather than assumed.**

    \widehat{v^α G}_k(η) = i^{|α|} \sum_j Ê(k)_j Φ_α(η - t·k)_j ,
    Φ_α = phiOf (coordDerivFamily (srcFourier f0)) α ,

pointwise in every `(k, η)`, with the **bilinear** coordinate contraction of the source and with
`Φ_α` the **genuine multi-index derivative family** of `\widehat{f^0}` rather than an assumed
identification.

Regime: that of `coeff_background_forcing`, with the hypothesis `hLeibniz` **removed** and two
things put in its place: `hsm : ContDiff ℝ ∞ (srcFourier f0)`, and `hα` fixing `α` as the word's
coordinate-multiplicity vector (which `coeff_background_forcing` left free, since it never had to
relate the two). `g` is no longer an argument.

**What is still assumed, and it is not `eq:P07-leibniz`:** the lemma's first conclusion,
`v^α G ∈ L¹ ∩ L²`, still arrives as `H`/`hH` (the `L²` class) and `hwint` (the `L¹` side) — the
source's Step 1, which needs joint measurability of the field synthesis and is a separate
development. And `hsm` is strictly stronger than the `C^m` that `ass:P07-f0`(F0a) supplies. -/
theorem coeff_background_forcing_deriv {N : ℕ} (t : ℝ)
    (Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hEh : Summable fun l => ‖Eh l‖)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (hsm : ContDiff ℝ ∞ (srcFourier f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ)
    (hα : ∀ k, (Finset.univ.filter fun i => jw i = k).card = α k)
    (hgrad : ∀ (j : Fin d) (n : ℕ), n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : ∀ j : Fin d, AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwint : ∀ j : Fin d, Integrable (velocityWeightedGrad jw f0 j))
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, fieldOfCoeff Eh p.1 j * velocityWeightedGrad jw f0 j p.2)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d (shear d (-t) H) k η
      = Complex.I ^ N * ∑ j, Eh k j
          * phiOf (coordDerivFamily (srcFourier f0)) α (η - t • latticeToEuclidean k) j :=
  coeff_background_forcing t Eh hEh f0 hf0 hdiff hf0' jw α (coordDerivFamily (srcFourier f0))
    hgrad hgradmeas hwint (fun j => leibniz_srcFourier hsm jw α hα j) H hH k η

/-- **`eq:P07-identity`'s vanishing zero mode, with `eq:P07-leibniz` proved.**
`\widehat{v^αG}_0(η) = 0`. Regime: `coeff_background_forcing_deriv`'s, plus `hE0`. -/
theorem coeff_background_forcing_zero_deriv {N : ℕ} (t : ℝ)
    (Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hEh : Summable fun l => ‖Eh l‖)
    (hE0 : Eh (0 : Fin d → ℤ) = 0)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (hsm : ContDiff ℝ ∞ (srcFourier f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ)
    (hα : ∀ k, (Finset.univ.filter fun i => jw i = k).card = α k)
    (hgrad : ∀ (j : Fin d) (n : ℕ), n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : ∀ j : Fin d, AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwint : ∀ j : Fin d, Integrable (velocityWeightedGrad jw f0 j))
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, fieldOfCoeff Eh p.1 j * velocityWeightedGrad jw f0 j p.2)
    (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d (shear d (-t) H) (0 : Fin d → ℤ) η = 0 :=
  coeff_background_forcing_zero t Eh hEh hE0 f0 hf0 hdiff hf0' jw α
    (coordDerivFamily (srcFourier f0)) hgrad hgradmeas hwint
    (fun j => leibniz_srcFourier hsm jw α hα j) H hH η

/-- **`eq:P07-identity-mod`, with `eq:P07-leibniz` proved.** The pointwise modulus form
`|\widehat{v^αG}_k(η)| ≤ ‖Ê_ε(t,k)‖·‖Φ_α(η−t·k)‖` with `Φ_α` the genuine derivative family.
Regime: `coeff_background_forcing_deriv`'s. -/
theorem norm_coeff_background_forcing_le_deriv {N : ℕ} (t : ℝ)
    (Eh : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (hEh : Summable fun l => ‖Eh l‖)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (hsm : ContDiff ℝ ∞ (srcFourier f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ)
    (hα : ∀ k, (Finset.univ.filter fun i => jw i = k).card = α k)
    (hgrad : ∀ (j : Fin d) (n : ℕ), n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : ∀ j : Fin d, AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwint : ∀ j : Fin d, Integrable (velocityWeightedGrad jw f0 j))
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, fieldOfCoeff Eh p.1 j * velocityWeightedGrad jw f0 j p.2)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    ‖srcCoeffIntegral d d (shear d (-t) H) k η‖
      ≤ ‖Eh k‖ * ‖phiOf (coordDerivFamily (srcFourier f0)) α
          (η - t • latticeToEuclidean k)‖ :=
  norm_coeff_background_forcing_le t Eh hEh f0 hf0 hdiff hf0' jw α
    (coordDerivFamily (srcFourier f0)) hgrad hgradmeas hwint
    (fun j => leibniz_srcFourier hsm jw α hα j) H hH k η

/-- **Item 27's deliverable for slice 5, with `eq:P07-leibniz` proved rather than assumed.**

`eq:P07-identity-mod` in the exact shape of `weightedCoeffSq_background_le`'s hypothesis `ha`, with
the physical field symbol `Ê_ε = fieldSymbol W ρ` (`eq:P07-field`) and `Φ_α` the **genuine
multi-index derivative family** `phiOf (coordDerivFamily (srcFourier f0)) α`.

**This is the declaration that now closes the whole chain**: slice 5's central hypothesis is
discharged from the definition of the background forcing *and* `Φ_α` is certified to be
`∂^α_ξ(iξ\widehat{f^0})`, with no identity left assumed. What remains assumed is the source's
Step 1 (`H`/`hH`/`hwint`, the `L¹ ∩ L²` class) and the regularity strengthening `hsm`.

Regime: `coeff_background_forcing_deriv`'s, with `Eh = fieldSymbol W ρ`. -/
theorem coeff_background_forcing_le_deriv {N : ℕ} (t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (hEh : Summable fun l => ‖fieldSymbol W ρ l‖)
    (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf0 : Integrable f0) (hdiff : Differentiable ℝ f0) (hf0' : Integrable (fderiv ℝ f0))
    (hsm : ContDiff ℝ ∞ (srcFourier f0))
    (jw : Fin N → Fin d) (α : Fin d → ℕ)
    (hα : ∀ k, (Finset.univ.filter fun i => jw i = k).card = α k)
    (hgrad : ∀ (j : Fin d) (n : ℕ), n ≤ N → Integrable fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ))‖)
    (hgradmeas : ∀ j : Fin d, AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => fderiv ℝ f0 v (EuclideanSpace.single j (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwint : ∀ j : Fin d, Integrable (velocityWeightedGrad jw f0 j))
    (H : CylinderL2 d d)
    (hH : (H : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => ∑ j, fieldOfCoeff (fieldSymbol W ρ) p.1 j * velocityWeightedGrad jw f0 j p.2) :
    ∀ᵐ p ∂(coeffMeasure d d),
      ‖srcCoeffIntegral d d (shear d (-t) H) p.1 p.2‖
        ≤ ‖fieldSymbol W ρ p.1‖
            * ‖phiOf (coordDerivFamily (srcFourier f0)) α
                (p.2 - t • latticeToEuclidean p.1)‖ :=
  coeff_background_forcing_le t W ρ hEh f0 hf0 hdiff hf0' jw α
    (coordDerivFamily (srcFourier f0)) hgrad hgradmeas hwint
    (fun j => leibniz_srcFourier hsm jw α hα j) H hH

end LandauDamping.Background
