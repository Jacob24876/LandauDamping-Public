---
module_path: LandauDamping/Gevrey/Bracket.lean
import_path: LandauDamping.Gevrey.Bracket
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p03a-scalar-bracket-multiplier
tags:
  - landau-damping
  - gevrey
  - japanese-bracket
  - peetre
  - time-gap
  - asymptotics
---

# Inequalities for the Japanese bracket `jbr`

## Main theorems

### P03 infra A1 — bracket triangle & Peetre (generic `jbr`)

Generic Japanese-bracket inequalities over any `[SeminormedAddGroup E]` (`lem:A-triangle`, `lem:A-peetre`). Not part of P01; they live with `jbr`'s calculus.

- `norm_le_jbr` — `‖X‖ ≤ ⟨X⟩`, from `⟨X⟩² = 1 + ‖X‖² ≥ ‖X‖²`.
- `jbr_add_le` — **`lem:A-triangle` (i)**: one-sided triangle `⟨X + Y⟩ ≤ ⟨X⟩ + ‖Y‖`.
- `jbr_le_jbr_add_norm_sub` — one-sided reverse bound `⟨X⟩ ≤ ⟨Y⟩ + ‖X - Y‖`.
- `abs_jbr_sub_le` — **`lem:A-triangle` (ii)**, reverse triangle `|⟨X⟩ - ⟨Y⟩| ≤ ‖X - Y‖`.
- `norm_sub_le_jbr_sub` — **`lem:A-triangle` (ii)**, second half `‖X - Y‖ ≤ ⟨X - Y⟩`.
- `jbr_add_le_sqrt_two_mul` — **`lem:A-peetre` (i)**: Peetre submultiplicativity `⟨X + Y⟩ ≤ √2 · ⟨X⟩ · ⟨Y⟩`.
- `jbr_rpow_add_le` — **`lem:A-peetre` (ii)**, power form: for `β ≥ 0`, `⟨X + Y⟩^β ≤ 2^(β/2) · ⟨X⟩^β · ⟨Y⟩^β`.

### P03 infra A3b — the Lipschitz-below engine

- `jbr_sub_ge_quarter` — **`lem:A-lipbelow`**: for `t ≥ 1` and `0 ≤ τ ≤ t`, `⟨t⟩ - ⟨τ⟩ ≥ (1/4)·(t - τ)`. Squares-only route, no `Real.sqrt` numerics; the `t ≥ 1` hypothesis is essential (it is what makes `⟨t⟩ ≤ 2t` hold).

### The scalar radius profile `t ↦ ⟨t⟩^{-a}` and its two decrement bounds

`⟨t⟩^{-a}` is P01's *closed-form* radius profile — the shape `lam` had before the P09 Slice B packet (`DEC-10`) replaced it by a tail integral. The three results below are the arithmetic the old time-gap proofs ran on, restated `lam`-free; `Gevrey/Radius.lean` composes them with `lam_sub_ge_delta_mul_jbr_rpow_sub` to keep P03's landed time-gap shapes true verbatim under the new radius.

- `continuous_jbr_rpow_mul` — continuity of `r ↦ a·r·⟨r⟩^(-a-2)`, the FTC integrand.
- `hasDerivAt_jbr_rpow_neg` — `d/dt ⟨t⟩^{-a} = -(a·t·⟨t⟩^{-a-2})` at every real `t`, the chain rule through `⟨t⟩ = √(1 + t²)`. Formerly the body of `hasDerivAt_lam`, which is now an FTC-2 statement instead.
- `jbr_rpow_neg_sub_eq_intervalIntegral` — `⟨τ⟩^{-a} - ⟨t⟩^{-a} = ∫_τ^t a·r·⟨r⟩^{-a-2} dr`, at every pair of reals. This is the identity that makes the two radii comparable.
- `jbr_rpow_neg_sub_ge_quarter` — **`lem:A-timegap`, the scalar core**: for `a ∈ (0,1]`, `t ≥ 1`, `0 ≤ τ ≤ t`, `⟨τ⟩^{-a} - ⟨t⟩^{-a} ≥ (a/4)·(t - τ)/(⟨τ⟩^a·⟨t⟩)`. Concave Bernoulli (`GevreyScalarInequalities.rpow_bernoulli_lower`) composed with `jbr_sub_ge_quarter`, at `u = ⟨τ⟩/⟨t⟩`.
- `jbr_rpow_neg_sub_ge_fallback` — **`rem:A-timegap-fallback`, the scalar core**: for `a > 0` and `0 ≤ τ ≤ t`, `⟨τ⟩^{-a} - ⟨t⟩^{-a} ≥ (a/2)·(t² - τ²)/⟨t⟩^{a+2}`, with no `t ≥ 1` gate. FTC on the identity above, bounding `⟨r⟩^{-a-2}` below by `⟨t⟩^{-a-2}`.

## Mathematical role

Everything here is a statement about `jbr` alone: no `LDParameters`, no Gevrey radius. Two groups by provenance — the reusable seminormed-group bracket inequalities of the `p03a-scalar-bracket-multiplier` packet (A1) and its Lipschitz-below engine (A3b), plus the scalar decrement bounds that the P09 Slice B packet extracted from the time-gap proofs when `lam` stopped being a closed form.

Splitting them out of `Gevrey/Radius.lean` is what keeps that file about `lam`: the seam is exactly "facts about the bracket" against "facts about the radius", and `Radius.lean` imports this module so no consumer's import list changed.

## Downstream users

`LandauDamping.Gevrey.Radius` (all three scalar engines, and the A1 inequalities transitively), and — through it — the `Echo/`, `Gevrey/Density/` and `Volterra/` trees, which consume the A1 bracket inequalities directly under the ambient `LandauDamping` namespace.

## Compatibility notes

Imports `Mathlib`, `AnalysisBase.FunctionSpaces.GevreyScalarInequalities` (for `rpow_bernoulli_lower`) and `LandauDamping.Parameters` (for `jbr`, `jbr_pos`, `jbr_real`). The A1 facts are stated over an abstract `[SeminormedAddGroup E]`; the A3b and scalar-profile results are on `ℝ`.

The A1/A3b statements and proofs are unchanged from their landed form in `Gevrey/Radius.lean` (itself a verbatim port of `PDE/Asymptotics/LandauDamping/GevreyRadius.lean` at TestProject tag `phase4-reference`), apart from four `show` tactics rewritten as `change` to satisfy `linter.style.show`.

## Deferred tasks

`alignment:` rows for the `p03a-scalar-bracket-multiplier` labels (`lem:A-triangle`, `lem:A-peetre`, `lem:A-lipbelow`, `lem:A-timegap`, `rem:A-timegap-fallback`) are still deferred, exactly as they were while these declarations lived in `Gevrey/Radius.lean` under a `p01-bootstrap-norms` page. This page now carries the right `source:` slug for them, so writing the rows is no longer blocked by the page split — it is blocked only on someone resolving the labels against the P03 infra tex. Sorry-free, axiom-clean.
