---
module_path: LandauDamping/Base/SchurTest.lean
import_path: LandauDamping.Base.SchurTest
namespace: SchurTest
dependency_layer: HarmonicAnalysis
status: production
source: p06pre-a-schur-test
alignment:
  - label: thm:pre-a-schur
    declaration: schur_test_l2
    status: proved
tags:
  - schur-test
  - mixed-l2
  - operator-bound
  - kernel-operator
  - cauchy-schwarz
  - fubini-tonelli
  - lintegral
  - memlp
  - eLpNorm
  - counting-measure
---

# Operator Schur test on `L²_t ℓ²_k`

The abstract operator **Schur test** on the mixed space `L²_t ℓ²_k`: a kernel
operator whose row masses are bounded by `A` and whose column masses are bounded
by `B` is bounded on `L²` with operator norm `≤ √(A·B)`. This is the `p06pre-a-schur-test`
support pre-packet; its deliverable `schur_test_l2` is the surface P06's
`cor:P06-operator` consumes. The Schur test is absent from both Mathlib and (at
migration time) the rest of this repository, hence this from-scratch construction.

## D1 representation

Because Mathlib has no `ℤ^d × ℝ^d` mixed `Lᵖ` type, the mixed space is
materialized as the **Option-B** scalar product-measure space:

- `Lat d = {k : PeriodicBox.LatticeVec d // k ≠ 0}` — the nonzero lattice modes
  (`LatticeVec d = Fin d → ℤ`);
- `X d = ℝ × Lat d` — time × nonzero mode;
- `mu_t = volume.restrict (Set.Ici 0)` — time measure on `[0, ∞)`;
- `count d = Measure.count` on `Lat d` — the mode counting measure;
- `ν d = mu_t ⊗ count d` — the Option-B product measure on `X d`.

The mixed norm `‖h‖_{L²_t ℓ²_k}` is then just `eLpNorm h 2 ν`, and the paper's
iterated `(∫⁻_t ∑'_k |h(t,k)|²)^{1/2}` shape is recovered by the `ν`-bridge
`lintegral_nu_eq` / `eLpNorm_two_eq_mixed`. The operator is carried on `ℝ≥0∞` as
far as possible: the estimates run through the nonnegative majorant `TKbar` (no
integrability side-conditions), and the `ℂ`-valued operator `TK` is recovered by
a triangle bridge `‖TK h‖ₑ ≤ TKbar` only at the well-definedness step. There is
**no** `ContinuousLinearMap`: the deliverable is an `eLpNorm` inequality with a
separate `MemLp` conclusion (Q4).

## Main definitions

- `Lat`, `X`, `mu_t`, `count`, `ν` — the Option-B mixed-space scaffolding
  above, with the cheap side-instances (`Countable`, `MeasurableSingletonClass`,
  `SigmaFinite`, `SFinite ν`) discharged.
- `kernelE` — `kernelE K t τ k ℓ = ENNReal.ofReal (K t τ k ℓ)`, the `ℝ≥0∞` lift of a
  nonnegative real kernel `K` (argument order: output `t`, source `τ`, output
  mode `k`, source mode `ℓ`).
- `rowSum` — `rowSum K t k = ∑'_ℓ ∫⁻_τ kernelE`, the Schur row mass at `(t,k)`.
- `colSum` — `colSum K τ ℓ = ∑'_k ∫⁻_t kernelE`, the Schur column mass at `(τ,ℓ)`.
- `TKbar` — `TKbar K h (t,k) = ∑'_ℓ ∫⁻_τ kernelE · |h(τ,ℓ)|`, the nonnegative
  `ℝ≥0∞` majorant operator (always defined).
- `TK` — `TK K h (t,k) = ∑'_ℓ ∫_τ (K:ℂ)·h(τ,ℓ)`, the `ℂ`-valued kernel operator.
- `RowBound`, `ColBound` — the row/column hypothesis predicates in
  the source everywhere-`sup` form (`∀ t k, rowSum ≤ ofReal A`, resp. columns).

## Main theorems

- `lintegral_nu_eq` — the foundational nonnegative `ν`-bridge: for
  measurable `G : X d → ℝ≥0∞`, `∫⁻ G ∂ν = ∫⁻_t ∑'_k G(t,k)`
  (`lintegral_prod` + `lintegral_count'`). Reused by MR-A/MR-B/MR-D.
- `measurable_kernelE` — the measurability helper for the `ℝ≥0∞` kernel lift on `X d × X d`.
- `measurable_setLIntegral_Ici` — measurability of a partial `∫⁻` over `[0, ∞)` in the remaining variable, from joint measurability of the integrand.
- `measurable_tsum_setLIntegral_Ici` — measurability of the `∑'_ℓ ∫⁻_τ`-shaped functions (`rowSum`/`TKbar` layer).
- `tsum_setLIntegral_eq_lintegral_nu` — `∑'_k ∫⁻_t G(t,k) = ∫⁻ G ∂ν`
  (`lintegral_nu_eq` + `lintegral_tsum`); the direct-order companion bridge.
- `tsum_setLIntegral_swap` — **MR-A** (`prop:pre-a-fubini`, generalized
  weighted form): for any nonnegative jointly-measurable `F : X d → X d → ℝ≥0∞`,
  the `(t,k)`- and `(τ,ℓ)`-iterations swap:
  `∑'_k ∫⁻_t ∑'_ℓ ∫⁻_τ F = ∑'_ℓ ∫⁻_τ ∑'_k ∫⁻_t F`. Route: rewrite each iterate as
  a `ν`-lintegral, swap with `lintegral_lintegral_swap` (`SFinite ν`), rewrite
  back. Stated for generic `F` (not the bare kernel) so the assembly can apply it
  to the weighted integrand `kernelE · |h|²` without re-deriving the swap.
- `TKbar_sq_le` — **MR-B** (CS-A form): pointwise weighted
  Cauchy–Schwarz at fixed `(t,k)`:
  `TKbar(t,k)² ≤ ofReal A · ∑'_ℓ ∫⁻_τ kernelE · |h(τ,ℓ)|²` under the row bound.
  Route B: the direct `√K` split `a = √kernelE`, `b = √kernelE·|h|` against `ν`,
  via `ENNReal.lintegral_mul_le_Lp_mul_Lq` at `HolderConjugate 2 2`. No bespoke
  weight measure. Carries `Measurable h` (internal interface, not `MemLp`).
- `lintegral_nnnorm_sq_nu_eq` — **MR-D** (standalone, off critical path): `∫⁻ ‖h‖² ∂ν = ∫⁻_t ∑'_k |h(t,k)|²`.
- `eLpNorm_two_eq_mixed` — **MR-D** `eLpNorm` corollary: `eLpNorm h 2 ν = (∫⁻_t ∑'_k |h|²)^{1/2}`.
  Documents the P06 consumption norm; the critical path uses `lintegral_nu_eq`
  directly, not this specialization.
- `lintegral_tsum_TKbar_sq_le` — **MR-C core** (`06` Steps 2–4): the `L²` majorant inequality on `ℝ≥0∞`:
  `∫⁻_t ∑'_k TKbar(t,k)² ≤ ofReal(A·B) · ∫⁻ ‖h‖² ∂ν`. Chains MR-B (Step 2, pull
  `A` out), MR-A (Step 3, order-swap the weighted integrand), and the column
  bound + `ν`-bridge (Step 4, absorb `B`, collapse to `∫⁻ ‖h‖² ∂ν`). Pure
  nonnegative estimate, no `eLpNorm` casts.
- `measurable_TKbar` — measurability of the nonnegative majorant `TKbar K h`, from joint measurability of the kernel and measurability of `h`.
- `enorm_TK_le_TKbar` — **MR-C well-definedness** (`06` Step 0): the everywhere triangle bridge `‖TK h (t,k)‖ₑ ≤ TKbar(t,k)` (needs only `0 ≤ K`).
- `memLp_TK` — **MR-C well-definedness**: the Q1 obligation *proved*,
  not assumed: `MemLp (TK K h) 2 ν` via an `aestronglyMeasurable_of_tendsto_ae`
  `Finset` partial-sum limit (Mathlib has no bare `Measurable`-`tsum` for a `ℂ`-series),
  from the a.e.-finiteness of `TKbar` (finite `∫⁻ TKbar²`).
- `schur_test_l2` — **MR-C deliverable**, the packet
  headline. For `d ≥ 1`, nonnegative jointly measurable `K`, Schur constants
  `A, B ≥ 0` (everywhere-`sup` form), and `h ∈ L²(ν)`:
  `MemLp (TK K h) 2 ν ∧ eLpNorm (TK K h) 2 ν ≤ ofReal(√(A·B)) · eLpNorm h 2 ν`.
  Membership from `memLp_TK`; bound from the triangle bridge + `ν`-bridge +
  the core inequality, with the `√(A·B)` cast via `ENNReal.ofReal_rpow_of_nonneg`
  / `Real.sqrt_eq_rpow`. The `MemLp h → Measurable` reduction passes to
  `h' = hmem.1.mk h`: since `count` gives every mode positive mass, the `ν`-a.e.
  equality `h =ᵐ h'` upgrades to a single `mu_t`-null set on which `h(·,ℓ) = h'(·,ℓ)`
  for **all** `ℓ`, so `TK K h = TK K h'` everywhere.

## Mathematical role

Supplies the abstract mixed-space Schur test that P06 lacks. The kernel operator
`TK` on `L²_t ℓ²_k` is bounded with norm `≤ √(A·B)` from independent row/column
mass bounds — the standard interpolation-free `L² → L²` boundedness criterion,
here specialized to the time × nonzero-mode measure space `ν`. All hard analysis
is carried on the nonnegative cone `ℝ≥0∞` through the majorant `TKbar`, making the
core estimates unconditional; the `ℂ`-operator `TK` and its `MemLp` membership are
recovered by the pointwise triangle bridge and a measurable-representative
reduction.

## Why this lives under `Base/`

Nothing here mentions a Landau-damping object — no parameters, no echo kernel, no
Vlasov-Poisson field. It is a generic operator-theoretic tool and therefore a
promotion candidate for `AnalysisBase` in a future batch. Do not add
domain-specific content to this module; that would forfeit the promotion.

A naming caution: `SchurTest.X d = ℝ × Lat d` (time × nonzero mode) is **not**
`AnalysisBase`'s `Geometry.X d = Fin d → ℝ` (the sup-normed ambient coordinate
space). The two are unrelated and live in different namespaces; do not open
`Geometry` here.

## Downstream users

Intended consumer (not yet migrated): P06's `cor:P06-operator` (the echo/resonance kernel bound
in the sibling pre-packet `p06pre-b-echo-resonance-sum`, feeding the main P06 `s > 1/3` estimate).
`schur_test_l2` is the headline surface; MR-A (`tsum_setLIntegral_swap`), MR-B
(`TKbar_sq_le`), MR-D (`eLpNorm_two_eq_mixed`), and the `ν`-bridges
(`lintegral_nu_eq`, `tsum_setLIntegral_eq_lintegral_nu`) are independently
reusable for other counting-measure × time estimates.

## Compatibility notes

- Imports: `Mathlib` and `AnalysisBase.Geometry.PeriodicBox` (only for the `LatticeVec`
  abbreviation; identical on both sides of the migration).
- **Option-B representation.** The mixed space is a scalar product measure
  `ν = mu_t ⊗ count` on `ℝ × Lat d`, not a mixed `Lᵖ` type (none exists in
  Mathlib). Downstream code consuming `schur_test_l2` must phrase its data as
  `h : ℝ × Lat d → ℂ` with `MemLp h 2 ν`.
- **No `ContinuousLinearMap`.** The deliverable is an `eLpNorm` inequality plus a
  separate `MemLp` conclusion (Q4). Consumers needing a bundled bounded operator
  must assemble the CLM themselves from these two facts.
- **Everywhere-`sup` hypothesis form.** `RowBound`/`ColBound` are `∀`-quantified
  (`rowSum ≤ ofReal A` for every `(t,k)`), matching the source (Q4), not an
  essential-sup / a.e. form.
- **`√(A·B)` constant.** The operator-norm constant is exactly `√(A·B)` (no hidden
  factor); the `ℝ / ℝ≥0∞` cast is the known error-prone step (Q3).

This is a **verbatim port** of `PDE/HarmonicAnalysis/SchurTest.lean` at TestProject
tag `phase4-reference`: statements and proofs are unchanged, only imports and the
module docstring differ.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; no deferred infrastructure gaps.
- MR-D is landed off the critical path as documentation of the P06
  consumption norm; the core assembly uses `lintegral_nu_eq` directly.
- Aggregator integration: not yet applicable in this repo (no `LandauDamping/Base.lean`
  aggregator file exists yet to add the import to).
