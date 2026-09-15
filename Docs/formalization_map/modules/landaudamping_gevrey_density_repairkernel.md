---
module_path: LandauDamping/Gevrey/Density/RepairKernel.lean
import_path: LandauDamping.Gevrey.Density.RepairKernel
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-Kflat-diff
    declaration: norm_Kflat_sub_Kern_le
    status: proved
  - label: eq:P11-Kflat-diff-lo
    declaration: norm_Kflat_sub_Kern_le_of_le
    status: proved
  - label: eq:P11-Kflat-diff-hi
    declaration: norm_Kflat_sub_Kern_le_of_lt
    status: proved
  - label: eq:P11-Kflat-diff-vanish
    declaration: norm_Kflat_sub_Kern_le_of_lt
    status: proved
  - label: eq:P11-Gk
    declaration: Gk
    status: proved
  - label: eq:P11-gradG
    declaration: norm_GkDeriv_le
    status: proved
  - label: eq:P11-increment
    declaration: norm_Gk_sub_Gk_le
    status: proved
tags:
  - landau-damping
  - p11
  - gevrey
  - density-source
  - gevrey-symbol
  - measure-theory
---

# `lem:P11-Kflat-diff` — the repaired kernel is `O(ε)` away from the exact one (P11 item 27)

## Main definitions
- `Gk` — **`eq:P11-Gk`**, `G_k(ζ) = (k·ζ)f̂⁰(ζ)`, the object whose increment is the whole defect.
- `pairCLM` — the `ℝ`-linear map `ζ ↦ (k·ζ)` into `ℂ`; its own Fréchet derivative.
- `GkDeriv` — the Leibniz derivative of `G_k`.

## Main theorems
- `jbr_rpow_add_le_add_rpow` — `⟨X+Y⟩^p ≤ ⟨X⟩^p + ⟨Y⟩^p`, `0 ≤ p ≤ 1`, at the plain bracket.
- `jbr_le_jbr_of_norm_le` — the bracket is monotone in the norm.
- `jbr_smul_latticeToEuclidean` — `⟨ku⟩ = ⟨|k|u⟩` at the moving trace, for `u ≥ 0`.
- `pairCLM_apply`, `norm_pairCLM_apply_le`, `norm_pairCLM_le` — Cauchy–Schwarz for the pairing.
- `hasFDerivAt_Gk` — the product rule for `G_k`.
- `norm_GkDeriv_le` — **`eq:P11-gradG`**, `|∇G_k(ζ)| ≤ |k|(|f̂⁰| + ⟨ζ⟩|∇f̂⁰|)`.
- `norm_f0hat_le_of_hG0` — the `f̂⁰` half of `(H_{f⁰})`.
- `norm_GkDeriv_le_gevrey` — the gradient half, in its uniform form.
- `norm_Gk_sub_Gk_le` — **`eq:P11-increment`**, the mean-value step.
- `integrable_thetaepsHeat_first_moment` — the heat kernel's first moment against the Gevrey
  weight is integrable. (A companion `integrable_thetaepsHeat` used to sit beside it, obtained from
  `integrable_thetaepsHeat_mul_gevrey` at `r = mu = 0` and therefore carrying that lemma's
  `hε1 : ε ≤ 1`. It was **deleted 2026-08-22** in favour of the strictly stronger and better-placed
  `FieldTrace.integrable_thetaepsHeat` — no `ε ≤ 1`, proved straight off
  `integral_thetaepsHeat` and `MeasureTheory.integral_undef` — and the two call sites below were
  re-pointed at it.)
- `integral_thetaepsHeat_first_moment_le` — **`lem:P11-heat-moment` at `j = 1`**, the packet's only
  source of `ε`-smallness.
- `Kern_eq_neg_mul_Gk`, `Kflat_eq_neg_mul_integral_Gk`, `continuous_Gk` — the two kernels written
  against the same probability measure.
- `norm_Kflat_sub_Kern_le_of_le` — **`eq:P11-Kflat-diff-lo`**, the low branch.
- `norm_Kflat_sub_Kern_le_of_lt` — **`eq:P11-Kflat-diff-hi`/`vanish`**, the high branch.
- `norm_Kflat_sub_Kern_le` — **`lem:P11-Kflat-diff`, the deliverable.**

## Mathematical role
The one estimate that makes the repair work, and the only place in the packet where an `ε` is
created. Two branches, one asymmetry (`rem:P11-two-branches`): above the cutoff `Π_ε(k) = 0` kills
`K^♭_ε` outright and the defect is exactly `−K`, which is *already* small at high `|k|`; below the
cutoff both kernels are integrals against the **same** probability measure `Θ_ε dw`, so the defect
is an increment of `G_k` over a displacement of size `|w|`, and the heat kernel's first moment
turns that `|w|` into an `ε`.

## Compatibility notes

**The mean value theorem is applied on a ball, not on a segment.** `Metric.closedBall (ku) ‖w‖` is
convex and contains both endpoints, and — this is the point — the Gevrey factor `e^{−λ₁⟨y⟩^{s_*}}`
is bounded on it **uniformly**, by `e^{λ₁⟨w⟩^{s_*}}e^{−λ₁⟨ku⟩^{s_*}}`, which is exactly the shape
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` wants. The segment parametrization of the
source would reproduce the same bound only after an extra change of variables. The uniformity comes
from `⟨ζ⟩^{s_*} ≤ ⟨y⟩^{s_*} + ⟨ζ−y⟩^{s_*} ≤ ⟨y⟩^{s_*} + ⟨w⟩^{s_*}`, i.e. subadditivity plus
monotonicity in the norm — and that is where `s_* ≤ 1` is spent.

**`(H_{f⁰})` is carried, not derived.** `eq:P11-HW2` is the two hypotheses `hW'` and `hG0`; the
`∇f̂⁰` half of `G₀` is used only here. `ass:P00-potential` is `not-formalized` in this repository
(P10's item 15 row), so carrying the decay of `Ŵ` and the Gevrey decay of `(f̂⁰, ∇f̂⁰)` as
hypotheses is the established convention, **not** a weakening — which is why every row of this page
is `proved`. `hgrad` names the derivative of `f̂⁰`; it is what makes `eq:P11-increment` a mean-value
estimate rather than an assumption, and it also supplies the continuity of `f̂⁰` that the
integrability step needs.

**Integrability is proved, not assumed.** The smeared integral `∫Θ_ε(w)G_k(ku−w) dw` is shown
integrable by dominating `‖G_k(ku−w)‖` through the increment bound itself, against
`Θ_ε·e^{λ₁⟨w⟩^{s_*}}⟨w⟩`. Without it the difference of the two integrals could not be split, and
a non-integrable Bochner integral would silently be `0` while the statement claimed a bound.

## Downstream users
`thm:P11-defect-repaired` (item 28, `Gevrey/Density/RepairDefect.lean`).
