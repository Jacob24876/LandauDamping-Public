---
module_path: LandauDamping/Gevrey/Radius.lean
import_path: LandauDamping.Gevrey.Radius
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p01-bootstrap-norms
alignment:
  - label: eq:P09-lamdagger-deriv
    declaration: hasDerivAt_lam
    status: proved
    source: p09-energy-bootstrap-improvement
  - label: eq:P09-lamdagger-deriv
    declaration: deriv_lam_eq
    status: proved
    source: p09-energy-bootstrap-improvement
  - label: eq:P09-lamdagger-Lambda
    declaration: neg_deriv_lam_ge
    status: proved
    source: p09-energy-bootstrap-improvement
  - label: eq:P09-gap
    declaration: lam_sub_eq_intervalIntegral
    status: proved
    source: p09-energy-bootstrap-improvement
  - label: eq:P09-gap
    declaration: lam_sub_ge_timegap
    status: partial
    source: p09-energy-bootstrap-improvement
    divergence: only the inequality half of `eq:P09-gap` is stated here - the integral
      *identity* `lam(tau) - lam(t) = a*delta*int_tau^t <u>^(-1-a)` is carried separately as
      `lam_sub_eq_intervalIntegral` - and, as `rem:P09-timegap` records, this shape does not
      dominate P03's `lem:A-timegap` form, which is why that form is kept alongside it as
      `lam_sub_ge_timegap_quarter` rather than being replaced.
  - label: lem:P01-lambda-monotone
    declaration: differentiable_lam
    status: proved
  - label: lem:P01-lambda-monotone
    declaration: deriv_lam_nonpos
    status: proved
  - label: lem:P01-lambda-monotone
    declaration: antitoneOn_lam
    status: proved
  - label: lem:P01-lambda-monotone
    declaration: lamInf_lt_lam
    status: proved
  - label: lem:P01-lambda-monotone
    declaration: lam_le_lam_zero
    status: partial
    divergence: the paper's `lam(t) <= lam(0)` and this repo's landed version were
      unrestricted in `t`; this one requires `0 <= t`, because the derivative-first radius
      adopted by P09 Slice B (`DEC-10`) is strictly decreasing on all of the real line, so
      the tail integral - and with it `lam` - grows without bound as `t` goes to minus
      infinity.
  - label: lem:P01-lambda-monotone
    declaration: lam_lt_lam1
    status: partial
    divergence: same gate as `lam_le_lam_zero`, through which it is proved - the landed
      statement held at every real `t` and this one requires `0 <= t`, because the
      derivative-first radius is strictly decreasing on all of the real line.
  - label: lem:P01-lambda-monotone
    declaration: tendsto_lam_atTop
    status: proved
tags:
  - landau-damping
  - gevrey
  - monotonicity
  - calculus
  - asymptotics
  - time-gap
---

# The Gevrey radius `lam t` and its calculus

## Main theorems

### The tail integral and FTC-2

- `integral_Ioi_eq_sub_intervalIntegral` — for globally integrable `f`, `∫_{(t,∞)} f = ∫_{(0,∞)} f - ∫_0^t f`, uniformly in the sign of `t`. The step that turns `lam`'s tail integral into a shape FTC-2 applies to. *General measure theory with no Landau-damping content — see `PROM-P09B-tail-integral`.*
- `continuous_lam_integrand`, `integrable_jbr_rpow_radius` — continuity and global integrability of `lam`'s integrand `u ↦ ⟨u⟩^{-1-a}`.
- `hasDerivAt_lam` — **`eq:P09-lamdagger-deriv`**: `λ̇†(t) = -(a·δ·⟨t⟩^{-1-a})` at every real `t`, by FTC-2 on a continuous integrand. This is the *specification* of the derivative-first radius, not a chain rule; the sign comes from the tail's orientation.
- `deriv_lam_eq` — the same value in `deriv` form.
- `differentiable_lam` — `Differentiable ℝ (lam P)`.
- `continuous_lam` — `Continuous (lam P)`. **Moved here from `Echo/Defs.lean`** by the P09 Slice B packet: it is a fact about the P01 radius, and P14's continuity module needs it without importing the `Echo/` tree. This is a **namespace change**, not only a file move: the landed name was `LandauDamping.Echo.continuous_lam` and the new fully-qualified name is `LandauDamping.continuous_lam`. Uses inside the `Echo/` tree resolve unqualified through the enclosing namespace; the one qualified consumer, `Gevrey/Density/Reaction/Majorant.lean`, needed the `Echo.` prefix stripped. `Echo.continuous_jbr`, which sits beside it in `Echo/Defs.lean`, was **not** moved and keeps its name.

### Sign, absorption, monotonicity

- `deriv_lam_nonpos'` — `deriv (lam P) t ≤ 0` at every real `t`.
- `deriv_lam_nonpos` — **MR2, sign**: the same for `t ≥ 0`. The hypothesis is now unnecessary and is kept only so the landed call sites do not move.
- `neg_deriv_lam_ge` — **`eq:P09-lamdagger-Lambda`, the point of the P09 Slice B packet**: `a·δ·⟨t⟩^{-2} ≤ -λ̇(t)` for `t ≥ 0`, i.e. the absorption hypothesis `(Λ)` holds with `c_λ = a·δ`, uniformly in the time horizon and **including `t = 0`**. Under P01's closed-form radius this is false at the origin for every `c_λ > 0`, which is register entry `DEC-10` and P08's flag F1; the reduction is `⟨t⟩^{-2} ≤ ⟨t⟩^{-1-a}` on the base `⟨t⟩ ≥ 1`, i.e. `a ≤ 1`.
- `antitone_lam` — `Antitone (lam P)` on **all** of `ℝ` (the derivative is negative everywhere), strictly more than P01's radius gave.
- `antitoneOn_lam` — **MR2, monotonicity**: `AntitoneOn (lam P) (Set.Ici 0)`.
- `lamInf_lt_lam` — **MR2 part 2**: `P.lamInf < lam P t` at every real `t` (the tail integral is strictly positive).
- `lam_le_lam_zero` — **MR2, upper bound, now gated**: `lam P t ≤ lam P 0` for `t ≥ 0`.
- `lam_lt_lam1` — `lam P t < P.lam1` for `t ≥ 0`.
- `tendsto_lam_atTop` — **MR2, limit**: `λ(t) → λ_∞` as `t → ∞`, via `MeasureTheory.intervalIntegral_tendsto_integral_Ioi`.

### The time gap

- `lam_sub_eq_intervalIntegral` — `λ(τ) − λ(t) = a·δ·∫_τ^t ⟨r⟩^{-1-a} dr`, at every pair of reals.
- `lam_sub_ge_timegap` — **`eq:P09-gap`, the ungated time gap**: for `0 ≤ τ ≤ t`, `λ(τ) − λ(t) ≥ a·δ·(t − τ)·⟨t⟩^{-1-a}`, by monotonicity of the integrand alone. **The landed `1 ≤ t` gate is gone**, which resolves the P03 human issue `A-timegap-small-t-gating` in the favourable direction (gate G-B1 branch (a) of the P09 Slice B blueprint).
- `lam_sub_ge_delta_mul_jbr_rpow_sub` — **the comparison that keeps P03's landed shapes alive**: for `0 ≤ τ ≤ t`, `λ†(τ) − λ†(t) ≥ δ·(⟨τ⟩^{-a} − ⟨t⟩^{-a})`. Both sides are interval integrals, of `a·δ·⟨r⟩^{-1-a}` and `a·δ·r·⟨r⟩^{-a-2}`, and `r/⟨r⟩ ≤ 1` on `[0,∞)`; so every bound P01's *closed-form* profile satisfied survives the redefinition verbatim. This is the single-case argument `rem:P09-timegap` says it did not find.
- `lam_sub_ge_timegap_quarter` — **`lem:A-timegap` (P03), preserved verbatim** under a new name: for `t ≥ 1`, `0 ≤ τ ≤ t`, `λ(τ) − λ(t) ≥ (a·δ/4)·(t − τ)/(⟨τ⟩^a·⟨t⟩)`. Proved as the comparison above composed with the scalar engine `jbr_rpow_neg_sub_ge_quarter` (`Gevrey/Bracket.lean`). Its ten call sites needed a rename and nothing else.
- `lam_sub_ge_timegap_fallback` — **`rem:A-timegap-fallback` (P03), statement unchanged**: for `0 ≤ τ ≤ t`, `λ(τ) − λ(t) ≥ (δ·a/2)·(t² − τ²)/⟨t⟩^{a+2}`, no `t ≥ 1` gate. Same route, through `jbr_rpow_neg_sub_ge_fallback`.

## Mathematical role

MR2 (`lem:P01-lambda-monotone`) of the `p01-bootstrap-norms` packet — the elementary single-variable calculus of the Gevrey radius — restated against P09's **derivative-first** radius `λ†` (`eq:P09-lamdagger`), which the P09 Slice B packet adopted repo-wide to resolve register entry `DEC-10`. `λ` is still differentiable, nonincreasing, pinned between `λ_∞` and `λ(0) < λ₁`, and convergent to `λ_∞`; what is new is `neg_deriv_lam_ge`, the absorption hypothesis `(Λ)` at every `t ≥ 0` including the origin, which is what P09 and P14 need and what the closed form could not supply.

Two statements regressed and are recorded as `partial` rows: `lam_le_lam_zero` and `lam_lt_lam1` now require `0 ≤ t`. One statement, `deriv_lam_eq_zero_iff` (`deriv (lam P) t = 0 ↔ t = 0`), was **deleted**: it is false for `λ†`, since `λ̇†(0) = -a·δ ≠ 0`. It had no consumers outside its own proof, and it was `DEC-10`'s evidence pointer, re-aimed in the same commit to `hasDerivAt_lam` and `neg_deriv_lam_ge`.

## Downstream users

`Echo/` (the time gap, through `lam_sub_ge_timegap_quarter` and `lam_sub_ge_timegap_fallback`), `Gevrey/Density/` and `Volterra/Resolvent/` (monotonicity and the `λ(t) ≤ λ(0)` freeze), `Gevrey/Background/` (`lam_lt_lam1`). P14's global bootstrap closure is the first consumer of `neg_deriv_lam_ge`.

## Compatibility notes

Imports `Mathlib` and `LandauDamping.Gevrey.Bracket` (which in turn carries `AnalysisBase.FunctionSpaces.GevreyScalarInequalities` and `LandauDamping.Parameters`). The generic `jbr` inequalities that used to live in this file — the P03 infra A1/A3b results — moved to `Gevrey/Bracket.lean` in the P09 Slice B packet, together with the two `lam`-free scalar engines extracted from the old time-gap proofs; no consumer's import list changed, because `Radius.lean` re-exports them by importing that module.

Three declarations carry `set_option linter.unusedVariables false in` for a deliberately-kept-but-unused `0 ≤ t` hypothesis: `deriv_lam_nonpos`, `neg_deriv_lam_ge` (that gate is `(Λ)`'s own regime) and `lam_sub_ge_timegap_fallback` (the landed signature).

## Deferred tasks

`PROM-P09B-tail-integral` — `integral_Ioi_eq_sub_intervalIntegral` is general measure theory and belongs in `AnalysisBase`; it is kept here deliberately, because the P09 Slice B packet was commissioned not to touch that repo. Sorry-free, axiom-clean otherwise.
