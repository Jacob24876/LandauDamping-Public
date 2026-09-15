import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Shear
import LandauDamping.Base.TorusLineDeriv.Engine
import LandauDamping.Gevrey.Background.Identity

/-!
# P08 slice 7, gate G2-B — product with a transported Fourier series is a shifted convolution

The analytic core of the discharge of the P02 Packet C identities. Everything here is about the
**position leg**: multiplying by a torus Fourier series `∑_ℓ e^{iℓ·z} c_ℓ` convolves the lattice
index, and evaluating that series along the free-transport characteristic `z ↦ z + t·v` inserts
the velocity phase `e^{i t ℓ·v}`, which is what shifts the velocity frequency by `−t·ℓ`.

## Two lemmas that exist nowhere, and one that is the template

**Absent from Mathlib and from both repositories** (grepped, 2026-08-06):

* the **modulation law** `\widehat{e_ℓ g}(k) = ĝ(k − ℓ)` on the multi-dimensional torus — Mathlib's
  `AddCircleMulti` has `mFourier_add`, `mFourier_neg` and `mFourierCoeff`, but no translation and no
  modulation lemma (`AnalysisBase`'s `mFourierCoeff_comp_sub` is the translation gap, filled there
  for the same reason);
* the **convolution law** `\widehat{(∑_ℓ e_ℓ c_ℓ)·g}(k) = ∑_ℓ c_ℓ ĝ(k − ℓ)`.

The template for the second is `LandauDamping.Background.mFourierCoeff_torusSynthesis_mul`
(`Gevrey/Background/Tensor.lean`), which is the **degenerate case `g = const`**: there the
convolution collapses to its single term `ℓ = k`, and `mFourierCoeff_mFourier_mul` plays the role
that `mFourierCoeff_mFourier_mul_fun` plays here. The dominated-convergence interchange is
identical — on the mass-one torus the dominating series is literally `∑_ℓ ‖c_ℓ‖ ∫‖g‖`.

## The transported series, and the sign

`fieldOfCoeff E (z + torusShift (t • v))` is `E(t, z + t·v)`: the shear at **`−t`**, since
`CylinderFourier.shearMap d t : (x,v) ↦ (x − t·v, v)` and hence
`shearMap d (−t) (x,v) = (x + t·v, v)` (P07's `Gevrey/Background/Identity.lean`, section *"The
shear sign — verified, not assumed"*, and `shearMap_neg_apply`). `mFourier_torusShift` then gives
the phase `e^{+i t ⟪ℓ, v⟫}`, whose sign is what turns `∫ e^{−i⟪v,η⟫}` into `∫ e^{−i⟪v, η − tℓ⟫}` —
i.e. the frequency shift is `η − t·ℓ`, matching `eq:P08-prodfourier`. **This is the first of the
two shear-sign checks the blueprint requires**, and it is a confirmation against that fixed
reference rather than a fresh determination.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-prodfourier2`,
`eq:P08-prodfourier`, `ass:P08-S`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier LandauDamping.Background
open scoped ComplexConjugate CylinderFourier

noncomputable section

variable {d : ℕ}

/-- `‖e^{i r}‖ = 1` with the real factor on the **right**, which is the order every phase in this
module is written in. Mathlib's `Complex.norm_exp_ofReal_mul_I` has it on the left. -/
theorem norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-! ## The modulation law on the torus -/

/-- **Modulation.** Multiplying by the character `e_ℓ` translates the Fourier index by `ℓ`:
`\widehat{e_ℓ g}(k) = ĝ(k − ℓ)`.

Absent from Mathlib (`AddCircleMulti` has no modulation or translation lemma) and from both
repositories; `Background.mFourierCoeff_mFourier_mul` is the special case `g = const`, where the
right-hand side degenerates to `δ_{ℓ,k}`.

Regime: every `ℓ`, `k` and every `g` — **no integrability hypothesis**, both sides being the same
integral of the same integrand. -/
theorem mFourierCoeff_mFourier_mul_fun (ℓ k : Fin d → ℤ) (g : UnitAddTorus (Fin d) → ℂ) :
    UnitAddTorus.mFourierCoeff (fun x => UnitAddTorus.mFourier ℓ x * g x) k
      = UnitAddTorus.mFourierCoeff g (k - ℓ) := by
  rw [mFourierCoeff_eq_integral_torusMeasure, mFourierCoeff_eq_integral_torusMeasure]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hidx : (-k + ℓ) = -(k - ℓ) := by abel
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← UnitAddTorus.mFourier_add, hidx]

/-- The same statement with the character phase carried as an extra scalar, in the shape the
dominated-convergence step below produces. -/
theorem integral_mFourier_neg_mul_mFourier_mul (ℓ k : Fin d → ℤ) (a : ℂ)
    (g : UnitAddTorus (Fin d) → ℂ) :
    (∫ x : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier (-k) x * (UnitAddTorus.mFourier ℓ x * (a * g x))
        ∂(torusMeasure d))
      = a * UnitAddTorus.mFourierCoeff g (k - ℓ) := by
  have h1 : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x * (UnitAddTorus.mFourier ℓ x * (a * g x))
        = a • (UnitAddTorus.mFourier (-k) x * (UnitAddTorus.mFourier ℓ x * g x)) := by
    intro x
    rw [smul_eq_mul]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_smul, smul_eq_mul,
    ← mFourierCoeff_mFourier_mul_fun ℓ k g, mFourierCoeff_eq_integral_torusMeasure]
  congr 1

/-! ## The convolution law on the torus -/

/-- **Product with a Fourier series is a convolution in the lattice index.**

`\widehat{(∑_ℓ e_ℓ c_ℓ)·g}(k) = ∑_ℓ c_ℓ ĝ(k − ℓ)`.

This is the position leg of `eq:P08-prodfourier2`, and it is the lemma that does not exist
anywhere. The proof is `Background.mFourierCoeff_torusSynthesis_mul`'s, with the constant second
factor replaced by an integrable one: the dominating series is `∑_ℓ ‖c_ℓ‖ · ∫‖g‖`, finite by `hc`
and `hg`.

Regime: `Summable (fun ℓ => ‖c ℓ‖)` and `g` integrable on the (mass-one) torus. No continuity or
boundedness of `g`. -/
theorem mFourierCoeff_torusSynthesis_mul_fun {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun ℓ : Fin d → ℤ => ‖c ℓ‖)
    {g : UnitAddTorus (Fin d) → ℂ} (hg : Integrable g (torusMeasure d))
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => torusSynthesis c x * g x) k
      = ∑' ℓ : Fin d → ℤ, c ℓ * UnitAddTorus.mFourierCoeff g (k - ℓ) := by
  set F : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ := fun ℓ x =>
    UnitAddTorus.mFourier (-k) x * (UnitAddTorus.mFourier ℓ x * (c ℓ * g x)) with hF
  have hnormF : ∀ (ℓ : Fin d → ℤ) (x : UnitAddTorus (Fin d)), ‖F ℓ x‖ = ‖c ℓ‖ * ‖g x‖ := by
    intro ℓ x
    simp only [hF, norm_mul, Background.norm_mFourier_apply, one_mul]
  have hmeas : ∀ ℓ : Fin d → ℤ, AEStronglyMeasurable (F ℓ) (torusMeasure d) := by
    intro ℓ
    simp only [hF]
    exact (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.mul
      ((UnitAddTorus.mFourier ℓ).continuous.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul hg.aestronglyMeasurable))
  have hint : ∀ ℓ : Fin d → ℤ, Integrable (F ℓ) (torusMeasure d) := by
    intro ℓ
    refine Integrable.mono' (hg.norm.const_mul ‖c ℓ‖) (hmeas ℓ)
      (Filter.Eventually.of_forall fun x => ?_)
    exact le_of_eq (hnormF ℓ x)
  have hIeq : ∀ ℓ : Fin d → ℤ, (∫ x, ‖F ℓ x‖ ∂(torusMeasure d))
      = ‖c ℓ‖ * ∫ x, ‖g x‖ ∂(torusMeasure d) := by
    intro ℓ
    rw [integral_congr_ae (Filter.Eventually.of_forall (hnormF ℓ)), integral_const_mul]
  have hsum : Summable fun ℓ : Fin d → ℤ => ∫ x, ‖F ℓ x‖ ∂(torusMeasure d) :=
    (hc.mul_right (∫ x, ‖g x‖ ∂(torusMeasure d))).congr fun ℓ => (hIeq ℓ).symm
  have hptw : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x • (torusSynthesis c x * g x)
        = ∑' ℓ : Fin d → ℤ, F ℓ x := by
    intro x
    rw [smul_eq_mul, torusSynthesis, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun ℓ => ?_
    simp only [hF]
    ring
  calc UnitAddTorus.mFourierCoeff (fun x => torusSynthesis c x * g x) k
      = ∫ x, ∑' ℓ : Fin d → ℤ, F ℓ x ∂(torusMeasure d) := by
        rw [mFourierCoeff_eq_integral_torusMeasure]
        exact integral_congr_ae (Filter.Eventually.of_forall hptw)
    _ = ∑' ℓ : Fin d → ℤ, ∫ x, F ℓ x ∂(torusMeasure d) :=
        (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = ∑' ℓ : Fin d → ℤ, c ℓ * UnitAddTorus.mFourierCoeff g (k - ℓ) :=
        tsum_congr fun ℓ => integral_mFourier_neg_mul_mFourier_mul ℓ k (c ℓ) g

/-- The convolution series converges absolutely: `∑_ℓ ‖c_ℓ‖ ‖ĝ(k−ℓ)‖ < ∞`, the coefficients of an
`L¹` function being bounded by `∫‖g‖` on the mass-one torus.

Regime: `Summable (fun ℓ => ‖c ℓ‖)` and `g` integrable. -/
theorem summable_conv_coeff {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun ℓ : Fin d → ℤ => ‖c ℓ‖)
    (g : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    Summable fun ℓ : Fin d → ℤ => ‖c ℓ * UnitAddTorus.mFourierCoeff g (k - ℓ)‖ := by
  refine Summable.of_nonneg_of_le (fun ℓ => norm_nonneg _) (fun ℓ => ?_)
    (hc.mul_right (∫ x, ‖g x‖ ∂(torusMeasure d)))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_le g (k - ℓ)) (norm_nonneg _)

/-! ## The mixed coefficient inherits the mode-uniform slice bound -/

/-- **`ass:P08-S`'s mode-uniform `L¹` bound passes to the mixed coefficient**:
`‖ĥ(m, ξ)‖ ≤ M` whenever every slice coefficient of `h` has velocity `L¹` norm at most `M`.

The source kernel `e^{−i⟪v,ξ⟫}` has modulus `1`, so the velocity integral of the kernel times the
slice coefficient is bounded by the `L¹` norm of the slice coefficient alone, which is `hM`.

Regime: every mode `m` and every velocity frequency `ξ`; the bound is uniform in **both**, because
`M` is bound outside the mode index exactly as `ProfileSliceRegular.coeff_l1_bounded` supplies it.
**No integrability hypothesis** — `norm_integral_le_integral_norm` holds for the Bochner integral
unconditionally, a non-integrable integral being `0`. -/
theorem norm_srcCoeffIntegral_le (h : CylinderL2 d d) (M : ℝ)
    (hM : ∀ m : Fin d → ℤ,
      (∫ v : EuclideanSpace ℝ (Fin d), ‖UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m‖) ≤ M)
    (m : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖srcCoeffIntegral d d h m ξ‖ ≤ M := by
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp (-(Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)))
            * UnitAddTorus.mFourierCoeff
                (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m‖
        = ‖UnitAddTorus.mFourierCoeff
              (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m‖ := by
    intro v
    rw [norm_mul, Background.norm_srcKernel, one_mul]
  rw [srcCoeffIntegral_apply]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  rw [integral_congr_ae (Filter.Eventually.of_forall hnorm)]
  exact hM m

/-- **Absolute convergence of the shifted convolution at the mixed coefficient.**
`∑_ℓ ‖c_ℓ · ĥ(k−ℓ, η−tℓ)‖ < ∞`: the coefficient family is absolutely summable and the mixed
coefficient is bounded by the mode-uniform slice bound `M`, uniformly in the shifted frequency.

This is the content of `PacketCFourier.summable`; `Discharge.lean`'s `summable_of_shear` is the
field-facing form.

Regime: every `t` (no sign condition), every `k`, `η`; `M` bound outside the mode index. -/
theorem summable_conv_srcCoeffIntegral (t : ℝ) {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun ℓ : Fin d → ℤ => ‖c ℓ‖) (h : CylinderL2 d d) (M : ℝ)
    (hM : ∀ m : Fin d → ℤ,
      (∫ v : EuclideanSpace ℝ (Fin d), ‖UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m‖) ≤ M)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    Summable fun ℓ : Fin d → ℤ =>
      c ℓ * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun ℓ => norm_nonneg _) (fun ℓ => ?_)
    (hc.mul_right M))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_srcCoeffIntegral_le h M hM _ _) (norm_nonneg _)

/-! ## The transported series: the velocity phase -/

/-- **The free-transport characteristic inserts the velocity phase.**

`(∑_ℓ e^{iℓ·z} c_ℓ)` evaluated at `z + t·v` is `∑_ℓ e^{iℓ·z} (e^{i t⟪ℓ,v⟫} c_ℓ)`, i.e. the same
series with coefficients modulated by `e^{i t⟪ℓ,v⟫}`.

**This is where the shear sign is spent.** `torusShift (t • v)` added to the position argument is
`shearMap d (−t)`, and `mFourier_torusShift` gives the phase with a `+` sign, which is what makes
the velocity frequency shift `η − t·ℓ` below rather than `η + t·ℓ`.

Regime: every `t`, `v`, `x` and every coefficient family; the identity is between two `tsum`s and
is termwise, so no summability is needed. -/
theorem torusSynthesis_shift (t : ℝ) (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    torusSynthesis c (x + torusShift (t • v))
      = torusSynthesis
          (fun ℓ => Complex.exp (Complex.I * ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ))
            * c ℓ) x := by
  rw [torusSynthesis, torusSynthesis]
  refine tsum_congr fun ℓ => ?_
  rw [mFourier_apply_add, mFourier_torusShift]
  have hinner : (inner ℝ (latticeToEuclidean ℓ) (t • v) : ℝ)
      = t * (inner ℝ (latticeToEuclidean (d := d) ℓ) v : ℝ) :=
    real_inner_smul_right _ _ _
  rw [hinner]
  ring

/-- The velocity phase folds into the source-normalized kernel: multiplying `e^{−i⟪v,η⟫}` by
`e^{i t⟪ℓ,v⟫}` gives `e^{−i⟪v, η − t·ℓ⟫}`.

**The sign check, in one line.** `η − t • latticeToEuclidean ℓ` on the right is
`eq:P08-prodfourier`'s `η − tℓ`. -/
theorem srcKernel_mul_phase (t : ℝ) (ℓ : Fin d → ℤ) (η v : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
        * Complex.exp (Complex.I * ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ))
      = Complex.exp (-(Complex.I * ((inner ℝ v (η - t • latticeToEuclidean ℓ) : ℝ) : ℂ))) := by
  rw [← Complex.exp_add]
  congr 1
  have hinner : (inner ℝ v (η - t • latticeToEuclidean (d := d) ℓ) : ℝ)
      = (inner ℝ v η : ℝ) - t * (inner ℝ (latticeToEuclidean (d := d) ℓ) v : ℝ) := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm v (latticeToEuclidean ℓ)]
  rw [hinner]
  push_cast
  ring

/-! ## The velocity leg — `eq:P08-prodfourier2` at the mixed coefficient -/

/-- **`eq:P08-prodfourier2`, discharged.** The mixed source-normalized coefficient of a profile
multiplied by a *transported* torus Fourier series is the shifted convolution

`\widehat{(∑_ℓ e^{iℓ·(z+tv)} c_ℓ)·h}(k, η) = ∑_ℓ c_ℓ · ĥ(k − ℓ, η − t·ℓ)`.

Two interchanges, both dominated: the torus one is
`mFourierCoeff_torusSynthesis_mul_fun`, the velocity one is `hM`'s uniform `L¹` bound on the slice
coefficients against `hc`'s summable field modulus.

**Where the sign lands.** `torusSynthesis_shift` turns the transport `z ↦ z + t·v` into the
velocity phase `e^{+it⟪ℓ,v⟫}`, and `srcKernel_mul_phase` folds that into the source kernel as
`η ↦ η − t·ℓ`. That minus sign is `eq:P08-prodfourier`'s, and it is inherited from
`shearMap d (−t) (x,v) = (x + t·v, v)` — see the module docstring.

Regime: every `t` (no sign condition), every summable coefficient family, every profile whose
slices satisfy `ass:P08-S`'s integrability (`hslice`, `hcoeff`, `hM`). The bound `M` is bound
**outside** the mode index. The identity is **pointwise** in `(k, η)`, not a.e.

`hslice` is asked for **almost every** `v`, not every `v`: it is spent only inside the `∀ᵐ v`
`have` below, and the a.e. form is the only one an `Lp`-constructed profile can supply
(`ProfileSliceRegular.slice_integrable`). -/
theorem srcCoeffIntegral_transported_mul (t : ℝ) {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun ℓ : Fin d → ℤ => ‖c ℓ‖)
    (h G : CylinderL2 d d)
    (hslice : ∀ᵐ v : EuclideanSpace ℝ (Fin d) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v))
        (torusMeasure d))
    (hcoeff : ∀ m : Fin d → ℤ,
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (M : ℝ) (hM : ∀ m : Fin d → ℤ,
      (∫ v : EuclideanSpace ℝ (Fin d), ‖UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m‖) ≤ M)
    (hG : (G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      torusSynthesis c (p.1 + torusShift (t • p.2)) * (h : Cylinder d d → ℂ) p)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d G k η
      = ∑' ℓ : Fin d → ℤ,
          c ℓ * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  classical
  set hslc : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) → ℂ := fun v m =>
    UnitAddTorus.mFourierCoeff
      (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m with hhslc
  set Phi : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ := fun ℓ v =>
    c ℓ • (Complex.exp (-(Complex.I *
        ((inner ℝ v (η - t • latticeToEuclidean ℓ) : ℝ) : ℂ))) * hslc v (k - ℓ)) with hPhi
  -- Each `Phi ℓ` is integrable, with `L¹` norm `‖c ℓ‖` times the slice bound.
  have hPhiInt : ∀ ℓ : Fin d → ℤ, Integrable (Phi ℓ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro ℓ
    simp only [hPhi, smul_eq_mul]
    exact ((Background.integrable_srcKernel_mul (hcoeff (k - ℓ))
      (η - t • latticeToEuclidean ℓ)).const_mul (c ℓ))
  have hPhiNorm : ∀ (ℓ : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)),
      ‖Phi ℓ v‖ = ‖c ℓ‖ * ‖hslc v (k - ℓ)‖ := by
    intro ℓ v
    simp only [hPhi, smul_eq_mul, norm_mul, Background.norm_srcKernel, one_mul]
  have hPhiIeq : ∀ ℓ : Fin d → ℤ,
      (∫ v, ‖Phi ℓ v‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
        = ‖c ℓ‖ * ∫ v, ‖hslc v (k - ℓ)‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro ℓ
    rw [integral_congr_ae (Filter.Eventually.of_forall (hPhiNorm ℓ)), integral_const_mul]
  have hMnn : (0 : ℝ) ≤ M := by
    refine le_trans (integral_nonneg fun _ => norm_nonneg _) (hM k)
  have hPhiSum : Summable fun ℓ : Fin d → ℤ =>
      ∫ v, ‖Phi ℓ v‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine Summable.of_nonneg_of_le (fun ℓ => integral_nonneg fun _ => norm_nonneg _)
      (fun ℓ => ?_) (hc.mul_right M)
    rw [hPhiIeq ℓ]
    exact mul_le_mul_of_nonneg_left (hM (k - ℓ)) (norm_nonneg _)
  -- Slicewise: the integrand of the left-hand side is the `ℓ`-sum of the `Phi ℓ`.
  have hslicewise : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
          * UnitAddTorus.mFourierCoeff
              (fun x : UnitAddTorus (Fin d) => (G : Cylinder d d → ℂ) (x, v)) k
        = ∑' ℓ : Fin d → ℤ, Phi ℓ v := by
    filter_upwards [ae_slice_of_ae_cylinderMeasure hG, hslice] with v hv hslv
    have hcv : Summable fun ℓ : Fin d → ℤ =>
        ‖Complex.exp (Complex.I * ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ)) * c ℓ‖ := by
      refine hc.congr fun ℓ => ?_
      rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
    have hcoe : UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (G : Cylinder d d → ℂ) (x, v)) k
          = ∑' ℓ : Fin d → ℤ,
              (Complex.exp (Complex.I * ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ)) * c ℓ)
                * hslc v (k - ℓ) := by
      rw [mFourierCoeff_congr_ae hv k]
      have hshift : ∀ x : UnitAddTorus (Fin d),
          torusSynthesis c (x + torusShift (t • v)) * (h : Cylinder d d → ℂ) (x, v)
            = torusSynthesis
                (fun ℓ => Complex.exp (Complex.I *
                  ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ)) * c ℓ) x
                * (h : Cylinder d d → ℂ) (x, v) := by
        intro x
        rw [torusSynthesis_shift]
      rw [funext hshift, mFourierCoeff_torusSynthesis_mul_fun hcv hslv k]
    rw [hcoe, ← tsum_mul_left]
    refine tsum_congr fun ℓ => ?_
    simp only [hPhi, smul_eq_mul, ← srcKernel_mul_phase t ℓ η v]
    ring
  calc srcCoeffIntegral d d G k η
      = ∫ v, ∑' ℓ : Fin d → ℤ, Phi ℓ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
        rw [srcCoeffIntegral]
        exact integral_congr_ae hslicewise
    _ = ∑' ℓ : Fin d → ℤ, ∫ v, Phi ℓ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        (integral_tsum_of_summable_integral_norm hPhiInt hPhiSum).symm
    _ = ∑' ℓ : Fin d → ℤ,
          c ℓ * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
        refine tsum_congr fun ℓ => ?_
        simp only [hPhi]
        rw [integral_smul, smul_eq_mul, srcCoeffIntegral]

/-! ## The dot-product form: finitely many transported series against finitely many profiles -/

/-- Summability over a product index whose **left factor is finite**: it suffices to be summable in
the right variable for each value of the left one, the outer sum being a finite sum. This is what
lets the `j`-sum of `eq:P08-prodfourier` ride inside a single dominated-convergence interchange
instead of needing its own additivity argument.

Regime: `ℝ`-valued, nonnegative, any finite `ι` and any `κ`. The family is taken **curried**, so
that the per-`i` summability hypothesis carries no product projections for the elaborator to
reduce. -/
theorem summable_prod_of_finite_left {ι κ : Type*} [Finite ι] (g : ι → κ → ℝ)
    (hg : ∀ (i : ι) (y : κ), 0 ≤ g i y) (h : ∀ i : ι, Summable (g i)) :
    Summable fun q : ι × κ => g q.1 q.2 :=
  (summable_prod_of_nonneg (f := fun q : ι × κ => g q.1 q.2)
    (fun q => hg q.1 q.2)).mpr ⟨fun i => h i, Summable.of_finite⟩

/-- **Finite additivity of the torus coefficient.** `mFourierCoeff` is an integral against a
modulus-one character, so a finite sum of integrable summands splits.

Regime: any index type and any finite index set; each summand integrable on the (mass-one) torus. -/
theorem mFourierCoeff_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → UnitAddTorus (Fin d) → ℂ) (hg : ∀ i ∈ s, Integrable (g i) (torusMeasure d))
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => ∑ i ∈ s, g i x) k
      = ∑ i ∈ s, UnitAddTorus.mFourierCoeff (g i) k := by
  have hint : ∀ i ∈ s, Integrable
      (fun x : UnitAddTorus (Fin d) => UnitAddTorus.mFourier (-k) x * g i x) (torusMeasure d) :=
    fun i hi => (hg i hi).bdd_mul
      (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => le_of_eq (Background.norm_mFourier_apply (-k) x))
  rw [mFourierCoeff_eq_integral_torusMeasure]
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [integral_finset_sum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mFourierCoeff_eq_integral_torusMeasure]
  simp only [smul_eq_mul]

/-- **The position leg of the dot-product display.** The `k`-th torus coefficient of a finite sum
`∑_i (∑_ℓ e_ℓ(x + t·v) c_i(ℓ)) ψ_i(x)` is the finite sum of the convolutions, each carrying the
velocity phase `e^{i t⟪ℓ,v⟫}` that `torusSynthesis_shift` produced.

This is `mFourierCoeff_torusSynthesis_mul_fun` summed over `i`; the finite additivity needs each
summand integrable, which is `continuous_torusSynthesis`'s Weierstrass bound against `hψ`.

Regime: `Summable (‖c_i(·)‖)` and `ψ_i` integrable for each `i`; every `t`, `v`, `k`. -/
theorem mFourierCoeff_sum_transported_mul {n : ℕ} (t : ℝ) (c : Fin n → (Fin d → ℤ) → ℂ)
    (hc : ∀ i : Fin n, Summable fun ℓ : Fin d → ℤ => ‖c i ℓ‖)
    (ψ : Fin n → UnitAddTorus (Fin d) → ℂ) (hψ : ∀ i : Fin n, Integrable (ψ i) (torusMeasure d))
    (v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun x => ∑ i, torusSynthesis (c i) (x + torusShift (t • v)) * ψ i x) k
      = ∑ i, ∑' ℓ : Fin d → ℤ,
          (Complex.exp (Complex.I * ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ)) * c i ℓ)
            * UnitAddTorus.mFourierCoeff (ψ i) (k - ℓ) := by
  have hcv : ∀ i : Fin n, Summable fun ℓ : Fin d → ℤ =>
      ‖Complex.exp (Complex.I * ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ)) * c i ℓ‖ := by
    intro i
    refine (hc i).congr fun ℓ => ?_
    rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
  have hfun : (fun x : UnitAddTorus (Fin d) =>
        ∑ i, torusSynthesis (c i) (x + torusShift (t • v)) * ψ i x)
      = fun x : UnitAddTorus (Fin d) =>
        ∑ i, torusSynthesis (fun ℓ => Complex.exp (Complex.I *
          ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ)) * c i ℓ) x * ψ i x := by
    funext x
    exact Finset.sum_congr rfl fun i _ => by rw [torusSynthesis_shift]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable
      (fun x : UnitAddTorus (Fin d) => torusSynthesis (fun ℓ => Complex.exp (Complex.I *
        ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ)) * c i ℓ) x * ψ i x)
      (torusMeasure d) := by
    intro i _
    exact (hψ i).bdd_mul (continuous_torusSynthesis (hcv i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => norm_torusSynthesis_le (hcv i) x)
  rw [hfun, mFourierCoeff_finset_sum Finset.univ _ hint k]
  exact Finset.sum_congr rfl fun i _ =>
    mFourierCoeff_torusSynthesis_mul_fun (hcv i) (hψ i) k

/-- **`eq:P08-prodfourier`'s analytic core** — the finite-sum (dot-product) generalization of
`srcCoeffIntegral_transported_mul`:

`\widehat{∑_i (∑_ℓ e^{iℓ·(z+tv)} c_i(ℓ))·H_i}(k, η) = ∑_i ∑_ℓ c_i(ℓ) · \widehat{H_i}(k−ℓ, η−t·ℓ)`.

The `i`-sum is what the source writes as the dot product `Ê(t,ℓ)·𝒟ₜ h`, so this is the shape
`PacketCFourier.prod_deriv` consumes. `srcCoeffIntegral` is an integral of an integral, so summing
over `i` would ordinarily carry its own integrability side conditions; the proof avoids them by
**reindexing the dominated-convergence interchange over `Fin n × ℤ^d`** and applying
`integral_tsum_of_summable_integral_norm` once, splitting the double sum afterwards with
`Summable.tsum_prod` and `tsum_fintype`. The `Fin n` factor being finite is what makes the product
family summable from the per-`i` majorants (`summable_prod_of_finite_left`).

**Where the sign lands.** Identical to `srcCoeffIntegral_transported_mul`: `torusSynthesis_shift`
turns `z ↦ z + t·v` into `e^{+it⟪ℓ,v⟫}` and `srcKernel_mul_phase` folds that into the kernel as
`η ↦ η − t·ℓ`. The shift produced here is therefore **the same** `η − t • latticeToEuclidean ℓ` that
the plain display produces — see `Discharge.lean`'s composition check.

Regime: every `t` (no sign condition), every `n`; `Summable (‖c_i(·)‖)` for each `i`, and each `H_i`
satisfying `ass:P08-S`'s three integrability data with its own mode-uniform bound `M i`, bound
**outside** the mode index. **Pointwise** in `(k, η)`.

`hslice` is asked for **almost every** `v` (per `i`); the finitely many null sets are merged by
`ae_all_iff` before the single `∀ᵐ v` `have` that spends them. -/
theorem srcCoeffIntegral_transported_sum_mul {n : ℕ} (t : ℝ) (c : Fin n → (Fin d → ℤ) → ℂ)
    (hc : ∀ i : Fin n, Summable fun ℓ : Fin d → ℤ => ‖c i ℓ‖)
    (H : Fin n → CylinderL2 d d) (G : CylinderL2 d d)
    (hslice : ∀ i : Fin n,
      ∀ᵐ v : EuclideanSpace ℝ (Fin d) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun x : UnitAddTorus (Fin d) => (H i : Cylinder d d → ℂ) (x, v))
        (torusMeasure d))
    (hcoeff : ∀ (i : Fin n) (m : Fin d → ℤ),
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (H i : Cylinder d d → ℂ) (x, v)) m)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (M : Fin n → ℝ) (hM : ∀ (i : Fin n) (m : Fin d → ℤ),
      (∫ v : EuclideanSpace ℝ (Fin d), ‖UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (H i : Cylinder d d → ℂ) (x, v)) m‖) ≤ M i)
    (hG : (G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ i, torusSynthesis (c i) (p.1 + torusShift (t • p.2)) * (H i : Cylinder d d → ℂ) p)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d G k η
      = ∑ i, ∑' ℓ : Fin d → ℤ,
          c i ℓ * srcCoeffIntegral d d (H i) (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  classical
  set hslc : Fin n → EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) → ℂ := fun i v m =>
    UnitAddTorus.mFourierCoeff
      (fun x : UnitAddTorus (Fin d) => (H i : Cylinder d d → ℂ) (x, v)) m with hhslc
  set Phi : Fin n × (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ := fun q v =>
    c q.1 q.2 • (Complex.exp (-(Complex.I *
        ((inner ℝ v (η - t • latticeToEuclidean q.2) : ℝ) : ℂ))) * hslc q.1 v (k - q.2)) with hPhi
  have hPhiInt : ∀ q : Fin n × (Fin d → ℤ), Integrable (Phi q)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro q
    simp only [hPhi, hhslc, smul_eq_mul]
    exact ((Background.integrable_srcKernel_mul (hcoeff q.1 (k - q.2))
      (η - t • latticeToEuclidean q.2)).const_mul (c q.1 q.2))
  have hPhiNorm : ∀ (q : Fin n × (Fin d → ℤ)) (v : EuclideanSpace ℝ (Fin d)),
      ‖Phi q v‖ = ‖c q.1 q.2‖ * ‖hslc q.1 v (k - q.2)‖ := by
    intro q v
    simp only [hPhi, smul_eq_mul, norm_mul, Background.norm_srcKernel, one_mul]
  have hMnn : ∀ i : Fin n, (0 : ℝ) ≤ M i := fun i =>
    le_trans (integral_nonneg fun _ => norm_nonneg _) (hM i k)
  have hPhiIeq : ∀ q : Fin n × (Fin d → ℤ),
      (∫ v, ‖Phi q v‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
        = ‖c q.1 q.2‖
            * ∫ v, ‖hslc q.1 v (k - q.2)‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro q
    rw [integral_congr_ae (Filter.Eventually.of_forall (hPhiNorm q)), integral_const_mul]
  have hPhiSum : Summable fun q : Fin n × (Fin d → ℤ) =>
      ∫ v, ‖Phi q v‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hmaj : Summable fun q : Fin n × (Fin d → ℤ) => ‖c q.1 q.2‖ * M q.1 :=
      summable_prod_of_finite_left (fun (i : Fin n) (ℓ : Fin d → ℤ) => ‖c i ℓ‖ * M i)
        (fun i _ => mul_nonneg (norm_nonneg _) (hMnn i))
        (fun i => (hc i).mul_right (M i))
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun _ => norm_nonneg _)
      (fun q => ?_) hmaj
    rw [hPhiIeq q]
    exact mul_le_mul_of_nonneg_left (hM q.1 (k - q.2)) (norm_nonneg _)
  have hIntSum : Summable fun q : Fin n × (Fin d → ℤ) =>
      ∫ v, Phi q v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun q => norm_nonneg _)
      (fun q => norm_integral_le_integral_norm _) hPhiSum)
  -- Slicewise: the integrand of the left-hand side is the product-indexed sum of the `Phi q`.
  have hslicewise : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
          * UnitAddTorus.mFourierCoeff
              (fun x : UnitAddTorus (Fin d) => (G : Cylinder d d → ℂ) (x, v)) k
        = ∑' q : Fin n × (Fin d → ℤ), Phi q v := by
    filter_upwards [ae_slice_of_ae_cylinderMeasure hG,
      (MeasureTheory.ae_all_iff (p := fun (v : EuclideanSpace ℝ (Fin d)) (i : Fin n) =>
        Integrable (fun x : UnitAddTorus (Fin d) => (H i : Cylinder d d → ℂ) (x, v))
          (torusMeasure d))).2 hslice] with v hv hslv
    have hae : (fun x : UnitAddTorus (Fin d) => (G : Cylinder d d → ℂ) (x, v))
        =ᵐ[torusMeasure d] fun x : UnitAddTorus (Fin d) =>
          ∑ i, torusSynthesis (c i) (x + torusShift (t • v))
            * (H i : Cylinder d d → ℂ) (x, v) := hv
    have hcoe : UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => (G : Cylinder d d → ℂ) (x, v)) k
          = ∑ i, ∑' ℓ : Fin d → ℤ,
              (Complex.exp (Complex.I * ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ))
                * c i ℓ) * hslc i v (k - ℓ) := by
      rw [mFourierCoeff_congr_ae hae k]
      exact mFourierCoeff_sum_transported_mul t c hc
        (fun i x => (H i : Cylinder d d → ℂ) (x, v)) hslv v k
    have hq : ∀ (i : Fin n) (ℓ : Fin d → ℤ),
        Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
            * ((Complex.exp (Complex.I * ((t * inner ℝ (latticeToEuclidean ℓ) v : ℝ) : ℂ))
              * c i ℓ) * hslc i v (k - ℓ))
          = Phi (i, ℓ) v := by
      intro i ℓ
      simp only [hPhi, smul_eq_mul, ← srcKernel_mul_phase t ℓ η v]
      ring
    have hsumq : Summable fun q : Fin n × (Fin d → ℤ) => Phi q v := by
      have hmaj : Summable fun q : Fin n × (Fin d → ℤ) =>
          ‖c q.1 q.2‖ * ∫ x, ‖(H q.1 : Cylinder d d → ℂ) (x, v)‖ ∂(torusMeasure d) :=
        summable_prod_of_finite_left
          (fun (i : Fin n) (ℓ : Fin d → ℤ) =>
            ‖c i ℓ‖ * ∫ x, ‖(H i : Cylinder d d → ℂ) (x, v)‖ ∂(torusMeasure d))
          (fun i _ => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
          (fun i => (hc i).mul_right
            (∫ x, ‖(H i : Cylinder d d → ℂ) (x, v)‖ ∂(torusMeasure d)))
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun q => norm_nonneg _)
        (fun q => ?_) hmaj)
      rw [hPhiNorm q v]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa only [hhslc] using
        norm_mFourierCoeff_le (fun x : UnitAddTorus (Fin d) =>
          (H q.1 : Cylinder d d → ℂ) (x, v)) (k - q.2)
    calc Complex.exp (-(Complex.I * ((inner ℝ v η : ℝ) : ℂ)))
          * UnitAddTorus.mFourierCoeff
              (fun x : UnitAddTorus (Fin d) => (G : Cylinder d d → ℂ) (x, v)) k
        = ∑ i, ∑' ℓ : Fin d → ℤ, Phi (i, ℓ) v := by
          rw [hcoe, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← tsum_mul_left]
          exact tsum_congr fun ℓ => hq i ℓ
      _ = ∑' i : Fin n, ∑' ℓ : Fin d → ℤ, Phi (i, ℓ) v := (tsum_fintype _).symm
      _ = ∑' q : Fin n × (Fin d → ℤ), Phi q v := hsumq.tsum_prod.symm
  calc srcCoeffIntegral d d G k η
      = ∫ v, ∑' q : Fin n × (Fin d → ℤ), Phi q v
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
        rw [srcCoeffIntegral]
        exact integral_congr_ae hslicewise
    _ = ∑' q : Fin n × (Fin d → ℤ),
          ∫ v, Phi q v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        (integral_tsum_of_summable_integral_norm hPhiInt hPhiSum).symm
    _ = ∑' (i : Fin n), ∑' ℓ : Fin d → ℤ,
          ∫ v, Phi (i, ℓ) v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        hIntSum.tsum_prod
    _ = ∑ i, ∑' ℓ : Fin d → ℤ,
          ∫ v, Phi (i, ℓ) v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := tsum_fintype _
    _ = ∑ i, ∑' ℓ : Fin d → ℤ,
          c i ℓ * srcCoeffIntegral d d (H i) (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun ℓ => ?_
        simp only [hPhi, hhslc]
        rw [integral_smul, smul_eq_mul, srcCoeffIntegral]

end

end LandauDamping.Nonlinear
