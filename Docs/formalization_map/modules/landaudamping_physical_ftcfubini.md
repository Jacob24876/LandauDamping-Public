---
module_path: LandauDamping/Physical/FTCFubini.lean
import_path: LandauDamping.Physical.FTCFubini
namespace: LandauDamping
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
---

# Differentiating a parametrized integral without a dominating function

## Main theorems

- `aestronglyMeasurable_deriv_prod` — the time derivative of a jointly measurable family is
  jointly measurable, being the pointwise limit of the difference quotients
  `(c/(n+1))⁻¹(G(s + c/(n+1), p) − G(s, p))`. The forward step `c` is a parameter so that a
  caller who knows `G` continuous on `[a, b + c] × Ω` discharges the hypothesis for every `n` at
  once.
- `integral_sub_integral_eq_intervalIntegral` — **FTC on each fibre, then Fubini**:
  `∫ G(b) dμ − ∫ G(a) dμ = ∫_a^b (∫ ∂G(s, ·) dμ) ds`, requiring **no dominating function** —
  only that the derivative is integrable on the product `[a,b] × Ω`.

## Mathematical role

The standard tool `MeasureTheory.hasDerivAt_integral_of_dominated_loc_of_deriv_le` needs a
pointwise dominating function valid uniformly for the parameter near the point. The physical
uniqueness class of `cleanLD.tex`'s `thm:MV` does not supply one: it controls the derivative in
`L¹` at every time, uniformly, and a family bounded in `L¹` uniformly is not dominated. That is
the finding recorded in `_formalization/deferrals.yaml` as `MATH-R10-time-derivative-route`, and
this module is the replacement route it names.

What comes out is the *integral* identity, from which the derivative statement follows by the
fundamental theorem of calculus in its second form as soon as the right-hand integrand is
continuous — a strictly weaker demand than domination, because it is a statement about the
*integrals* rather than about the integrands.

## Interval and regime

Every s-finite measure, every `a ≤ b`, complex-valued integrand. Nothing here is specific to
Landau damping, to the physical class, or to the Vlasov equation.

## Downstream users

`LandauDamping/Physical/ProfileIntegral.lean` and, through it, blueprint items 19.25 and 19.30.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- **Promotion candidate**, filed as `PROM-R10-ftc-fubini`: both statements are generic measure
  theory and belong in `AnalysisBase`, with the codomain generalized from the complex numbers to
  a complete normed space. Stated concretely here because that is the only instantiation in this
  repository and a concrete codomain elaborates faster.
