---
module_path: LandauDamping/Limit/RegularizerBounded.lean
import_path: LandauDamping.Limit.RegularizerBounded
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-reg-bounded
    declaration: CJ
    status: partial
    divergence: "the constant `C_J` is an explicit closed expression -- the Peetre factor
      `2^{(sigma+1)/2}` of `sobolevGevreyWeight_prod_le_of_bare` times the `L^1` mass of the
      Gevrey-weighted heat kernel, bounded uniformly for `0 < eps <= 1` by P11's Gaussian-Gevrey
      absorption constant -- rather than the source's unspecified `C_J(d,m,sigma,eps_1)`. It does
      not in fact depend on `eps_1` (the absorption is uniform on the whole regime `0 < eps <= 1`),
      so the argument is retained but unused; the source's `C_J >= 1` is `one_le_CJ`."
  - label: lem:P15-reg-bounded
    declaration: enerFun_Jeps_le
    status: partial
    divergence: "the `J_eps` half, and the source states it for `J_eps = M_{theta_eps} S_eps`
      while the Lean is proved for the landed **repaired** regularizer
      `J^flat_eps = M_{theta_eps} Pi_eps` of `MATH-P11-repair-intake`, in which the Gaussian
      Fourier multiplier is replaced by the mode cutoff `Pi_eps(k) = 1_{|k| <= 1/eps}`. Under the
      repair the `k`-side factor is a **contraction** rather than merely bounded, so the Lean
      conclusion is at least as strong as the source's at the same constant, and the whole content
      is the `Theta_eps *` convolution. Same member-wise convention as the `S_eps` half, and the
      measurability, `L^2` and `!= top` side conditions the `ℝ≥0∞`-to-`ℝ` passage needs are
      explicit hypotheses."
  - label: lem:P15-reg-bounded
    declaration: enerFun_Seps_le
    status: partial
    divergence: "the `S_eps` half, in the **member-wise** reading: the regularizer is applied to
      each member of the velocity-moment family separately, so the quantity bounded is
      `sum_alpha ||B(t,grad)(S_eps (v^alpha h)^)||_{L^2}` rather than the energy of the moment
      family recomputed for `S_eps h`; the two differ by the Leibniz terms of `lem:P00-Smap`, which
      is exactly what the source's own proof of this half computes. In this reading the bound is a
      **contraction** (constant `1 <= C_J`), since `sigma_eps` is a pointwise multiplier of modulus
      at most one, and the source's `t >= 0` is not needed."
tags:
  - landau-damping
  - p15
  - regularizer
---

# `LandauDamping/Limit/RegularizerBounded.lean`

`lem:P15-reg-bounded`: both regularizers are bounded on the `𝓔_t`-quantity of `def:P15-Enorm`,
with one constant uniform in `t` and in `ε ∈ (0, ε₁]`.

## Main definitions

- `thetaYoungConst` — the `Θ_ε` Young `L¹` factor, `GammaStarMoment d 0 (σ+1) (λ(0)) s`.
- `CJ` — the constant of `lem:P15-reg-bounded`.

## Main theorems

- `mixedBracket_zero` — `⟨0,ξ⟩ = ⟨ξ⟩`, the zero-lattice slice of the mixed bracket.
- `CJ_def`, `one_le_CJ`, `CJ_pos`, `CJ_nonneg` — the constant's API.
- `gevreyNormB_Seps_le` — the single-multi-index `S_ε` bound, a contraction.
- `enerFun_Seps_le` — `lem:P15-reg-bounded`, `S_ε` half.
- `young_convolution_L2_E` — Young `L¹ ∗ L² → L²` transported from the sup-normed carrier `X d` to
  `EuclideanSpace ℝ (Fin d)`, where the velocity-frequency fibre lives.
- `lintegral_conv_sq_le` — Young's inequality in the `ℝ≥0∞` form the weighted functional is stated
  in, so no `MemLp` side condition has to be threaded through the `k`-sum.
- `heatGevreyKernel`, `heatGevreyKernel_nonneg`, `continuous_heatGevreyKernel`, `integrable_heatGevreyKernel`, `integral_heatGevreyKernel_le` — the Gevrey-weighted heat kernel
  `Θ_ε(w)e^{λ(t)⟨w⟩^s}⟨w⟩^{σ+1}` and its `L¹` mass, bounded uniformly for `0 < ε ≤ 1` by P11's
  Gaussian–Gevrey absorption constant. This is the `Θ_ε` half's whole quantitative content.
- `enorm_Jeps_le_lintegral` — the fibre of `J^♭_ε` bounded by the convolution integral, with
  `Π_ε` contributing only a factor `≤ 1` (`Pieps_le_one`).
- `gevrey_weight_mul_thetaeps_le` — the Peetre step `B(t,k,η) ≤ 2^{(σ+1)/2}B(t,k,η−ξ)·(kernel)(ξ)`,
  i.e. `sobolevGevreyWeight_prod_le_of_bare` at `ℓ = 0`.
- `lintegral_gevrey_Jeps_le`, `gevreyNormB_Jeps_le` — the per-`k` and per-multi-index bounds.
- `enerFun_Jeps_le` — `lem:P15-reg-bounded`, `J^♭_ε` half.

## Mathematical role

The `𝓔_t`-boundedness of the regularizers is what lets `cor:P15-field-appl` read the field bound at
`u := J_ε f_ε(t)` from the P14 energy bound, and what makes `rem:P15-no-contraction-claim`
necessary — the source is careful **not** to claim the regularizer contracts `𝓔_t`, because the
`Θ_ε` half genuinely does not.

## Downstream users

`cor:P15-field-appl`, `lem:P15-reg-error`.

## Compatibility notes

`Jeps` is the **repaired** `J^♭_ε = M_{ϑ_ε}Π_ε` of `MATH-P11-repair-intake`, not the source's
`M_{ϑ_ε}S_ε`. Under the repair the `k`-side factor is a modulus-`≤1` indicator, hence a
contraction, and the whole content of the `J` half is the `Θ_ε ∗` convolution.

## Deferred tasks

See the module docstring's two divergence sections; both are recorded as `alignment:` rows.
