---
module_path: LandauDamping/Limit/GlobalData/EnergyDeriv.lean
import_path: LandauDamping.Limit.GlobalData.EnergyDeriv
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p09-energy-bootstrap-improvement
tags:
  - landau-damping
  - p22
  - global-data
  - energy-identity
  - gevrey
  - dominated-differentiation
---

# `LandauDamping/Limit/GlobalData/EnergyDeriv.lean`

P22 **Layer D item D4, part 1**: differentiating a Gevrey-weighted coefficient square in time at a
**moving** Gevrey radius. This is the analytic engine `eq:P09-E` runs on; item D4 itself is
`Limit/GlobalData/Energy.lean`.

## Main theorems

- `abs_deriv_lam_le` — `|λ̇(t)| ≤ a·δ` at **every** real time, no window and no horizon.
- `gevEnergyDeriv`, `gevEnergyDeriv_apply` — the frequency-wise derivative of
  `Ψ_{r,λ(s),s}(k,η)²·‖h(s,k,η)‖²`, named so the domination hypothesis can be stated against it.
- `hasDerivAt_sq_sobolevGevreyWeight_mul_norm` — the pointwise derivative, by the product rule.
- `integrable_const_mul_exp_neg_mixedBracket_rpow` — the stretched-exponential majorant is
  `coeffMeasure`-integrable (the Bochner companion of the landed `[0,∞]` statement).
- `exists_bound_gevEnergyDeriv` — the window-uniform integrable majorant, with the constant bound
  outside the field, the vector field, the time and the frequency.
- `aestronglyMeasurable_of_slope` — the derivative family's measurability, **derived** from the
  pointwise `HasDerivAt` rather than assumed.
- `aestronglyMeasurable_sobolevGevreyWeight_mul_norm_sq` — the Gevrey twin of the (`private`)
  fixed-weight measurability helper in `Limit/CauchyRepair/Energy.lean`.
- `weightedCoeffSq_zero_gevreyMul` — the Gevrey weight moves from the field into the functional.
- `memLp_two_gevreyMul_of_gevBound` — `L²`-membership of the weighted field, from a Gevrey envelope.
- `weightedCoeffSq_toReal_hasDerivAt_of_gevBound` — **the engine**.

## Mathematical role

`Limit.sq_sobolevNormQ_hasDerivAt` (P15a Layer H-C item 36) differentiates `t ↦ 𝓜_W(a(t))` under
`∑'_k ∫dη` at a weight `W` that does **not** move with the time. `eq:P09-E` is not in that
situation: `def:P01-quantities` measures `𝖰` against `Ψ_{σ+1,λ†(t),s}`, whose Gevrey *radius*
shrinks, and the derivative the radius contributes is the whole reason the dissipation term exists.
At a frozen frequency, with `X = ⟨k,η⟩` and `B = X^{P.s}`,

```
Ψ_{r,λ(t),s}(k,η)²‖a(t,k,η)‖² = X^{2r}·e^{2λ(t)B}·‖a(t,k,η)‖² ,
∂_t[·] = 2λ̇(t)·Ψ_{r+P.s/2,λ(t),s}²‖a‖² + 2·Ψ_{r,λ(t),s}²·Re(conj(a)·∂_t a) .
```

**The first summand is the dissipation, and the order was checked rather than assumed.** At
`r = P.sigma + 1` the shifted order is `P.sigma + 1 + P.s/2`, and `LandauDamping.dissD`
(`Gevrey/Dissipation.lean`) is at `P.sigma + P.s/2 + 1` — the same real number. That arithmetic is
what makes `(E)`'s left-hand side `𝖰(t) + 2∫(−λ̇)𝖣` and not something else.

## The majorant: three factors, and the exponent gap pays for two of them

Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` needs **one** integrable function
dominating the frequency-wise derivative on a whole time window.

- `|λ̇(s)| ≤ P.a·P.delta`, at every real `s`. `LandauDamping.deriv_lam_eq` gives the closed form
  `−a·δ·⟨s⟩^{−1−a}` and `⟨s⟩ ≥ 1` with `−1−a < 0` caps the `rpow` at `1`. **No window is spent
  here**, which is what lets the majorant be time-free.
- `Ψ_{r+P.s/2,λ(s),s}²‖a(s)‖²`: the moving radius is beaten by a fixed `μ ≥ λ(s)`
  (`LandauDamping.sobolevGevreyWeight_mono_lam`), then Layer C's exponent-gap workhorse
  `Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order` turns a Gevrey envelope at radius
  `λ' > 0`, exponent `P.sstar`, into `K·e^{−(λ'/2)⟨k,η⟩^{P.sstar}}`. **That workhorse's weight
  radius is arbitrary**, which is exactly why a *fixed* majorant can serve a *moving* weight.
- `Ψ_{r,λ(s),s}²·|Re(conj(a)·∂_t a)|`: split as `(Ψ‖a‖)·(Ψ‖∂_t a‖)`, each factor beaten at margin
  `λ'/4`, the two halves recombining to `e^{−(λ'/2)⟨k,η⟩^{P.sstar}}`. This is the one place a Gevrey
  envelope on the **vector field** is consumed.

`P.s < P.sstar` (`LDParameters.hs`) is never used directly here; it is spent inside the workhorse.

## What is derived rather than assumed

`hasDerivAt_integral_of_dominated_loc_of_deriv_le` wants `AEStronglyMeasurable` of the derivative
family at the base point, and **nothing in the tree proves `Limit.regProfileRhs` measurable**.
`aestronglyMeasurable_of_slope` gets it from the pointwise `HasDerivAt` instead: the derivative is
the `atTop` limit of the slopes at `s_n = t + 1/(n+1)`, each a scalar multiple of a difference of
fields `RegProfileSolution.hmeas` already measures, and
`MeasureTheory.aestronglyMeasurable_of_tendsto_ae` closes it. That keeps the engine — and hence item
D4 — free of any measurability claim about the vector field.

## Compatibility notes

- **⚠ The import order of this file is load-bearing and is not alphabetical.**
  `AnalysisBase.FunctionSpaces.GevreyGaussianScalar` (reached through
  `LandauDamping.Limit.GlobalData.Envelope` → `…GlobalData.Modulus`) has a deliberately thin Mathlib
  closure; when its module is merged **first**, the resulting instance table resolves `Module ℝ ℂ`
  as `LieAlgebra.ofAssociativeAlgebra.toModule`, which is defeq to the normed-space instance but
  does not unify with `NormedSpace.toIsBoundedSMul`. `IsBoundedSMul.continuousSMul` then dead-ends
  and **every fresh `HasDerivAt (f : ℝ → ℂ)` statement in the file fails to elaborate** with
  `failed to synthesize ContinuousSMul ℝ ℂ` (`ContinuousLinearMap.smulRight`, which unfolds
  `HasDerivAt`, needs it). Listing `LandauDamping.Limit.CauchyRepair.Energy` first fixes the table.
  Register entry `HYG-P22-import-order-continuousSMul`; the header comment repeats it in place.
- **The window is open and two-sided**, `Set.Ioo (t − rad) (t + rad)`, with **no sign condition on
  `t`**. The forward half-line enters only at the consumer, where `RegProfileSolution.heqn` lives.
- **`μ` is a hypothesis, not `lam P 0`.** The engine asks only that `lam P` be dominated by some
  `μ ≥ 0` on the window; the consumer picks `μ := lam P 0` through
  `LandauDamping.lam_le_lam_zero`, which is where `0 ≤ s` is spent.
- **Nonvacuous**: at `h ≡ 0`, `Fs ≡ 0` every hypothesis holds at `G = 0` and both sides are `0`.

## Downstream users

`Limit/GlobalData/Energy.lean` (item D4) is the only consumer; the engine is stated at a free
Sobolev order so that the energy order `σ+1` and the dissipation order `σ+P.s/2+1` are one theorem.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; `#print axioms` probes for every declaration here are in
  `Meta/AxiomsAudit.lean`.
- **`HYG-P22-import-order-continuousSMul`** — the import-order dependence above is a live trap for
  any future module that imports `GlobalData/Envelope` and states a `HasDerivAt` on a `ℂ`-valued
  curve. The entry carries the diagnosis and the two candidate real fixes (widen
  `GevreyGaussianScalar`'s imports in `AnalysisBase`, or add the missing `ContinuousSMul ℝ ℂ`
  instance path), neither attempted here.
- **`HYG-axioms-audit-hard-cap`** and **`HYG-all-lean-hard-cap`** — this landing grows both files;
  the growth is recorded in those entries rather than absorbed.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

The two majorants this module builds -- `exists_bound_gevEnergyDeriv` (Mathlib's domination slot)
and the integrability side conditions inside
`weightedCoeffSq_toReal_hasDerivAt_of_gevBound` -- ran on the pinned exponent-gap workhorse
`Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order`, which is **false at equal exponents**.
They now run on `Limit.exists_{sq_,}sobolevGevreyWeight_gevBound_sameExponent_exp_le_class`
(`Limit/GlobalData/ModulusSameExponentClass.lean`).

What changed in the statements: the hypothesis pair `(hmu : 0 <= mu) (hlam' : 0 < lam')` became the
single **radius gap** `hgap : mu < lam'`; the envelopes are at `P.s` rather than `P.sstar`; and
every margin `lam'/2`, `lam'/4` became `(lam' - mu)/2`, `(lam' - mu)/4`. `memLp_two_gevreyMul_of_gevBound`
likewise takes `lam P t < lam'` and reaches
`Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent`. Nothing else moved: the three factors the
module docstring lists are paid in the same order, by the same lemmas, with the gap in place of the
exponent trade.
