import AnalysisBase.HarmonicAnalysis.ApproximateIdentityL2
import LandauDamping.Limit.Scattering

/-!
# The calculus core of flag F5: FTC in the fibre, Minkowski in the time parameter

`ScatteringData.duhamelIncrement` was re-contracted on 2026-09-06 (register entry
`MATH-P15-duhamel-F5`, trigger (b)) so that its right-hand side is the **mode-sum** envelope
`streamFieldEnvelope` rather than the field's physical-space `W^{1,∞}` norm. This module supplies
the calculus half of what is then needed: given a coefficient family that is differentiable in
time *fibrewise* and whose derivative has a controlled fibre-`L²` norm, the `X_scat` increment is
bounded by the time integral of that control.

    ‖f(t') − f(t)‖_{X_scat} ≤ #{|α| ≤ N_scat}·∫_t^{t'} ‖∂_τ f(τ)‖_{L²(coeffMeasure)} dτ .

## The mechanism, and the one nonelementary ingredient

`sobolevWeight 0` is the constant weight `1`, so each summand of `xscatNorm` is an
`L²(coeffMeasure d d)` norm (`sobolevNormQ_zero_eq_eLpNorm`). At a fixed coefficient index the
increment is the fundamental theorem of calculus,
`∫_t^{t'} ∂_τ f(τ,p) dτ = f(t',p) − f(t,p)`, which needs nothing but the pointwise `HasDerivAt`
and interval integrability of the derivative *at that fibre*. Crossing from that fibrewise
identity to the `L²` norm of the increment is **Minkowski's integral inequality over the time
parameter**, and that is the only nonelementary step:

    ‖∫_t^{t'} g(τ,·) dτ‖_{L²} ≤ ∫_t^{t'} ‖g(τ,·)‖_{L²} dτ .

⚠ **Correction to the R10 re-pricing.** That pricing recorded this inequality (its item R4) as
"absent in both repositories, and general-purpose, so it belongs in `AnalysisBase`". It is in
fact **already landed there**, for arbitrary σ-finite/s-finite measures and every `1 ≤ p < ∞`:
`FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general`
(`AnalysisBase/HarmonicAnalysis/ApproximateIdentityL2.lean`), already used in this repository at
`Limit/RegularizerError/HeatDiff.lean`. The census that reported it missing looked only at
`Cylinder/Weighted/CoeffSqMinkowski.lean` (binary) and `Base/CountableMinkowskiL2.lean`
(`ℕ`-indexed). Nothing general-purpose is added here; `coeffMeasure d d` is σ-finite by
`instSigmaFiniteCoeffMeasure`, and the specialization to `X_scat` is this project's own.

## What the reduction leaves open

`xscatNorm_sub_le_envelope_of_hasDerivAt` states the bundle field's exact conclusion from four
inputs. As of 2026-09-06, at the `ε`-limit unregularized profile family:

* **(i) fibrewise `HasDerivAt`** — landed, `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep`
  (`EpsilonLimit/HkmClass/MomentEquation.lean`), but on the **open** `Ioo 0 T` of a single
  horizon, and under the budget `N + q ≤ ⌊m⌋` with `d < 2q` and `|γ| + 1 ≤ N`. At `|α| ≤ N_scat`
  that is `N_scat + 1 + q ≤ ⌊m⌋`, strictly more than `ScatteringData.hNscat`'s
  `N_scat + 1 ≤ ⌊m⌋` — the bundle would have to buy `q > d/2` further moments.
* **(ii) fibrewise interval integrability of the derivative** — **not landed**. The tree contains
  no `IntervalIntegrable` statement at `unregProfileRhs`; the only landed integrability is the
  hypothesis field `EpsilonLimitEquationSetup.rhs_intervalIntegrable`, at `regProfileRhs` and
  `ε > 0` only.
* **(iii) joint measurability of the derivative on `CoeffIndex d d × ℝ`** — **not landed**, and it
  is what Tonelli inside Minkowski consumes. The nearest input is
  `EpsilonLimitEquationSetup.continuousOn_limitCoeffRep_prod` (joint continuity in `(t, η)` at a
  fixed mode, `α = 0` only) composed with
  `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`.
* **(iv) the fibre-`L²` bound by the envelope** — **not landed in this shape**.
  `norm_unregProfileRhs_le_of_sup` (`HkmClass/RhsLineBound.lean`) has the right structure — its
  constant is the field's `ℓ¹` mode sum, which `Nonlinear.field_l1_le_one_bracket` turns into
  `streamDensityNorm` — but it is a pointwise bound growing in `‖η − τk‖`, not an `L²` one;
  `EpsilonLimitEquationSetup.norm_unregProfileRhs_limit_le` is `L²`-summable but at a
  `τ`-**uniform** constant, which cannot produce a decaying integrand.

None of the four is a Plancherel bridge, a Hölder inequality at the cylinder, or a Gevrey
membership at `α ≠ 0`: those three were residuals of the *sup-norm* statement and the
re-contraction removed them. Separately — and independently of this file — the field is still not
dischargeable anywhere: `ScatteringData` has no inhabitant in this tree but `scatteringData_zero`
(`MATH-R6-scatteringdata-unconstructed`), the `ε` limit is horizon-indexed
(`MATH-P15E-global-pointwise-representative`), and `MATH-R10-continuity-sign-convention` records
that the bundle's `hcurrent` is, as spelled, unsatisfiable at any equation-solving family. So the
reduction below is what a *future* instance would consume, not something this tree can run today.

## Interval and regime

The core theorem is on any `t ≤ t'`; the envelope corollary additionally needs `0 ≤ t`, since
`streamFieldEnvelope` is only nonnegative on the forward half-line. Nothing here constrains the
family at negative times, and no decay rate `g` is privileged — the corollary holds at every `g`.

## Source

`_formalization/r10_duhamel_increment_recontract.blueprint.md` (Stage 2), and register entry
`_formalization/deferrals.yaml#MATH-P15-duhamel-F5`.

## Main definitions and theorems

* `Limit.xscatNorm_sub_le_of_hasDerivAt` — FTC in the fibre plus Minkowski in time, on `X_scat`.
* `Limit.xscatNorm_sub_le_envelope_of_hasDerivAt` — the same, in `duhamelIncrement`'s own shape.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace MeasureTheory MultiIndex

open scoped ENNReal

variable {d : ℕ}

theorem xscatNorm_sub_le_of_hasDerivAt {Nscat : ℕ} {t t' : ℝ} (htt : t ≤ t')
    {a a' : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ} {Φ : ℝ → ℝ≥0∞}
    (hderiv : ∀ α ∈ multiIndexLeDeg d Nscat, ∀ p : CoeffIndex d d, ∀ τ ∈ Set.Icc t t',
      HasDerivAt (fun s => a s α p) (a' τ α p) τ)
    (hint : ∀ α ∈ multiIndexLeDeg d Nscat, ∀ p : CoeffIndex d d,
      IntervalIntegrable (fun τ => a' τ α p) volume t t')
    (hjoint : ∀ α ∈ multiIndexLeDeg d Nscat,
      AEStronglyMeasurable (Function.uncurry fun (p : CoeffIndex d d) (τ : ℝ) => a' τ α p)
        ((coeffMeasure d d).prod (volume.restrict (Set.Ioc t t'))))
    (hbd : ∀ α ∈ multiIndexLeDeg d Nscat, ∀ τ ∈ Set.Ioc t t',
      eLpNorm (a' τ α) 2 (coeffMeasure d d) ≤ Φ τ)
    (hfin : (∫⁻ τ in Set.Ioc t t', Φ τ) ≠ ⊤) :
    xscatNorm Nscat (fun α => a t' α - a t α)
      ≤ (multiIndexLeDeg d Nscat).card * (∫⁻ τ in Set.Ioc t t', Φ τ).toReal := by
  classical
  set ν : Measure ℝ := volume.restrict (Set.Ioc t t') with hνdef
  have key : ∀ α ∈ multiIndexLeDeg d Nscat,
      sobolevNormQ 0 (a t' α - a t α) ≤ (∫⁻ τ in Set.Ioc t t', Φ τ).toReal := by
    intro α hα
    -- (i) the fibrewise fundamental theorem of calculus
    have hFTC : (fun p : CoeffIndex d d => ∫ τ, a' τ α p ∂ν) = a t' α - a t α := by
      funext p
      have h1 : (∫ τ in t..t', a' τ α p) = a t' α p - a t α p :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hderiv α hα p x (by rwa [Set.uIcc_of_le htt] at hx)) (hint α hα p)
      have h2 : (∫ τ in t..t', a' τ α p) = ∫ τ in Set.Ioc t t', a' τ α p :=
        intervalIntegral.integral_of_le htt
      rw [hνdef, ← h2, h1, Pi.sub_apply]
    -- (ii) the fibre norms are dominated by `Φ`
    have hrhs_le : (∫⁻ τ, eLpNorm (a' τ α) 2 (coeffMeasure d d) ∂ν)
        ≤ ∫⁻ τ in Set.Ioc t t', Φ τ := by
      rw [hνdef]
      exact setLIntegral_mono' measurableSet_Ioc fun τ hτ => hbd α hα τ hτ
    have hrhs_top : (∫⁻ τ, eLpNorm (a' τ α) 2 (coeffMeasure d d) ∂ν) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin hrhs_le
    -- (iii) Minkowski's integral inequality over the time parameter
    have hmink := FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general
      (mu := coeffMeasure d d) (nu := ν) (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) (hjoint α hα) hrhs_top
    rw [hFTC] at hmink
    obtain ⟨hmem, hle⟩ := hmink
    rw [sobolevNormQ_zero_eq_eLpNorm hmem.aestronglyMeasurable]
    exact ENNReal.toReal_mono hfin (le_trans hle hrhs_le)
  calc xscatNorm Nscat (fun α => a t' α - a t α)
      = ∑ α ∈ multiIndexLeDeg d Nscat, sobolevNormQ 0 (a t' α - a t α) := rfl
    _ ≤ ∑ _α ∈ multiIndexLeDeg d Nscat, (∫⁻ τ in Set.Ioc t t', Φ τ).toReal :=
        Finset.sum_le_sum key
    _ = (multiIndexLeDeg d Nscat).card * (∫⁻ τ in Set.Ioc t t', Φ τ).toReal := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **`ScatteringData.duhamelIncrement`, reduced to four analytic inputs.**

Exactly the shape of the bundle field, at a family `f` with derivative family `f'`:

    ‖f(t') − f(t)‖_{X_scat} ≤ C_Duh ∫_t^{t'} Θ_g(τ) dτ ,   0 ≤ t ≤ t' ,

granted (i) the pointwise `HasDerivAt` on `[t,t']` at every retained `α` and every coefficient
index, (ii) fibrewise interval integrability of the derivative, (iii) joint measurability of the
derivative on `CoeffIndex d d × ℝ` — the Tonelli input Minkowski needs — and (iv) the fibre-`L²`
bound `‖∂_τ f(τ,α)‖_{L²} ≤ K·Θ_g(τ)` with `#{|α| ≤ N_scat}·K ≤ C_Duh`.

That list is the whole remaining cost of flag F5 on the re-contracted statement: it contains no
Plancherel bridge, no Hölder at the cylinder and no Gevrey membership at `α ≠ 0`, all of which the
sup-norm form needed. See the module docstring for which of the four are landed today. -/
theorem xscatNorm_sub_le_envelope_of_hasDerivAt {P : LDParameters d} {C_W : ℝ} {Nscat : ℕ}
    {t t' g K CDuh : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (hCW : 0 < C_W) (hK : 0 ≤ K)
    {f f' : ℝ → (Fin d → ℕ) → MixedCoeffField d d}
    (hderiv : ∀ α ∈ multiIndexLeDeg d Nscat, ∀ p : CoeffIndex d d, ∀ τ ∈ Set.Icc t t',
      HasDerivAt (fun s => mixedCoeffUncurry (f s α) p) (mixedCoeffUncurry (f' τ α) p) τ)
    (hint : ∀ α ∈ multiIndexLeDeg d Nscat, ∀ p : CoeffIndex d d,
      IntervalIntegrable (fun τ => mixedCoeffUncurry (f' τ α) p) volume t t')
    (hjoint : ∀ α ∈ multiIndexLeDeg d Nscat,
      AEStronglyMeasurable
        (Function.uncurry fun (p : CoeffIndex d d) (τ : ℝ) => mixedCoeffUncurry (f' τ α) p)
        ((coeffMeasure d d).prod (volume.restrict (Set.Ioc t t'))))
    (hbd : ∀ α ∈ multiIndexLeDeg d Nscat, ∀ τ ∈ Set.Ioc t t',
      eLpNorm (mixedCoeffUncurry (f' τ α)) 2 (coeffMeasure d d)
        ≤ ENNReal.ofReal (K * streamFieldEnvelope P C_W (f τ 0) g τ))
    (henv : IntegrableOn (fun τ => streamFieldEnvelope P C_W (f τ 0) g τ) (Set.Ioc t t'))
    (hCDuh : ((multiIndexLeDeg d Nscat).card : ℝ) * K ≤ CDuh) :
    xscatNorm Nscat (fun α => mixedCoeffUncurry (f t' α) - mixedCoeffUncurry (f t α))
      ≤ CDuh * ∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (f τ 0) g τ := by
  classical
  set Θ : ℝ → ℝ := fun τ => streamFieldEnvelope P C_W (f τ 0) g τ with hΘdef
  have hΘ0 : ∀ τ ∈ Set.Ioc t t', 0 ≤ Θ τ := fun τ hτ =>
    streamFieldEnvelope_nonneg P hCW (f τ 0) g (le_trans ht (le_of_lt hτ.1))
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc t t')] fun τ => K * Θ τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact mul_nonneg hK (hΘ0 τ hτ)
  have hnnΘ : ∀ᵐ τ ∂(volume.restrict (Set.Ioc t t')), (0 : ℝ) ≤ Θ τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hΘ0 τ hτ
  have hheq : ENNReal.ofReal (∫ τ in Set.Ioc t t', K * Θ τ)
      = ∫⁻ τ in Set.Ioc t t', ENNReal.ofReal (K * Θ τ) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal (henv.const_mul K) hnn
  have hfin : (∫⁻ τ in Set.Ioc t t', ENNReal.ofReal (K * Θ τ)) ≠ ⊤ := by
    rw [← hheq]; exact ENNReal.ofReal_ne_top
  have hIΘ : (0 : ℝ) ≤ ∫ τ in Set.Ioc t t', Θ τ := integral_nonneg_of_ae hnnΘ
  have htoReal : (∫⁻ τ in Set.Ioc t t', ENNReal.ofReal (K * Θ τ)).toReal
      = K * ∫ τ in Set.Ioc t t', Θ τ := by
    rw [← hheq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_const_mul]
  have hmain := xscatNorm_sub_le_of_hasDerivAt (Nscat := Nscat) (t := t) (t' := t')
    (a := fun τ α => mixedCoeffUncurry (f τ α)) (a' := fun τ α => mixedCoeffUncurry (f' τ α))
    (Φ := fun τ => ENNReal.ofReal (K * Θ τ)) htt hderiv hint hjoint hbd hfin
  rw [htoReal] at hmain
  refine le_trans hmain ?_
  have hstep : ((multiIndexLeDeg d Nscat).card : ℝ) * (K * ∫ τ in Set.Ioc t t', Θ τ)
      = (((multiIndexLeDeg d Nscat).card : ℝ) * K) * ∫ τ in Set.Ioc t t', Θ τ := by ring
  rw [hstep]
  exact mul_le_mul_of_nonneg_right hCDuh hIΘ

end Limit

end LandauDamping
