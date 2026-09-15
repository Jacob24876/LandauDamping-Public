---
module_path: LandauDamping/Limit/GlobalData/SourceHin.lean
import_path: LandauDamping.Limit.GlobalData.SourceHin
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: eq:P11-Hin-flat
    declaration: continuous_Hin_of_initialClass
    status: partial
    chapter: P23 Layer I
    divergence: "NOT the label's identity. `eq:P11-Hin-flat` DEFINES the flat initial source
      `H^in`; this declaration proves that the expression the label defines is CONTINUOUS in `t`,
      which is what `GlobalData13.hHinmeas` needs and which the label does not state at all. The
      integrand is the label's own, character for character, and no other clause of it is
      formalized here."
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - initial-data
  - continuity
---

# `LandauDamping/Limit/GlobalData/SourceHin.lean`

P23 **Layer I**, item I3: the initial-data source term of `eq:P11-Hin-flat` is continuous in time,
which is `GlobalData13.hHinmeas` (P13 H17) at the `GlobalData13.hHinf` pinning.

## Main theorems

- `lt_weight_order` — `d < sigma + b + 5`, the integrability threshold the initial class's own
  weight order clears, from `sigma > b + d + 10` and `b > 6`.
- `continuous_fibre` — the initial fibre is continuous (`InitialClass.continuous_fibre`), read off
  `hregin`'s `S3RegX` after dividing out the weight.
- `exists_fibreBound` — the initial fibre carries a per-mode polynomial envelope of order
  `sigma + b + 5` (`InitialClass.exists_fibreBound`), from `hbddin` and `exp >= 1`.
- `continuous_integral_thetaepsHeat_mul_of_fibreBound` — the single-mode dominated-convergence
  engine at a **static** fibre: a `Theta_eps`-convolution against a polynomially decaying fibre is
  continuous in the centre.
- `continuous_Hin_of_initialClass`, `measurable_Hin_of_initialClass` — **item I3**, in the two
  shapes the assembly uses.

## Mathematical role

In `Hin(t,k) = int Theta_eps(tk - xi) Pi_eps(k) fhat^in_k(xi) dxi` only the heat kernel's centre
moves with `t`, so the dominating function is uniform in time and no local window and no envelope
budget enter — unlike the solution side (item H2), where the field itself moves.

The majorant comes from the initial class itself. `InitialClass.hbddin` (P13 H31) bounds the fibre
*against* `sobolevGevreyWeight (sigma+b+5) lam1 s k xi`, and that weight is
`<k,xi>^{sigma+b+5} * exp(lam1 <k,xi>^{s}) >= <k,xi>^{sigma+b+5}` at `lam1 >= 0`. So the class
already carries the per-mode envelope `<k,xi>^{sigma+b+5} ||fhat^in_k(xi)|| <= S_k`, and
`sigma + b + 5 > d`, which is exactly the decay
`Limit.integrable_mixedBracket_rpow_neg_order` needs.

The envelope is **per mode** — `hbddin`'s constant depends on `k` — so this is not a
`Limit.EnvBound` and `Limit.continuous_integral_thetaepsHeat_mul_of_envBound` does not apply. The
engine here is that theorem with the field's time dependence removed and its mode-uniform envelope
replaced by a bound at one mode.

Measurability of the *fibre itself* is a separate step. `InitialClass.aestronglyMeasurable_norm_fibre`
measures the modulus, which is what P13 H30 needed; the integrand here is the ℂ-valued fibre, so
`continuous_fibre` extracts continuity from `hregin`'s smooth weighted fibre in the `X d` chart,
divides out the continuous nowhere-vanishing weight
(`CylinderFourier.continuous_sobolevGevreyWeight_inv`) and transports the result off the chart with
`Limit.continuous_of_continuous_chart`.

## Downstream users

Item **I5** (`Limit.measurable_H_of_solution`, the `hHmeas` field) and item **I8**
(`Limit.globalData13_of_solution`), where `measurable_Hin_of_initialClass` is the `hHinmeas` field.

## Compatibility notes

The conclusion holds at **every** real `t`, where `GlobalData13.hHinmeas` asks only for
measurability; no positivity of `t` is used. `continuous_fibre` and `exists_fibreBound` are stated
in the `Limit.InitialClass` namespace but live here rather than in `Limit/Admissible.lean`, because
they are needed only by this item and by nothing in the class's own file.

## Deferred tasks

None.

## R11 Part A -- the datum radius is a parameter (2026-09-11)

The four `Limit.InitialClass`-consuming theorems here now take
`{lam' : R} (IC : Limit.InitialClassAt P lam' f_in)` and read the weight at `lam'`. The only real
edit is in `exists_fibreBound`, where `Limit.zero_le_lam1 P` becomes `IC.radius_nonneg` -- the class
carries its own radius nonnegativity. At `lam' = P.lam1` every statement is the landed one.
