---
module_path: LandauDamping/Gevrey/Symbols.lean
import_path: LandauDamping.Gevrey.Symbols
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p03-gevrey-multiplier-algebra
alignment:
  - label: lem:P03-bracket-triangle
    declaration: mixedBracket_rpow_add_le
    status: proved
    divergence: clause (iii), Peetre's inequality ⟨X+Y⟩^β ≤ 2^{β/2}⟨X⟩^β⟨Y⟩^β;
      clauses (i) and (ii) of the same lemma are not formalized here.
  - label: lem:P03-subadd
    declaration: symbolA_add_le
    status: proved
    divergence: the lemma's closing consequence for the multiplier A, not its two
      opening bracket displays.
  - label: lem:P03-product-A
    declaration: symbolA_prod_le
    status: proved
    divergence: the A-multiplier display of the product rule.
  - label: lem:P03-product-A
    declaration: symbolB_prod_le
    status: proved
    divergence: the B-multiplier display of the same product rule, in the form with
      the extra bracket factor on the second argument.
  - label: lem:P11-symbol-split
    source: p11-density-source-easy-terms
    declaration: sobolevGevreyWeight_prod_le_of_bare
    status: proved
    divergence: the source writes the added form `Psi(X+Y) <= 2^{r/2} Psi(X) e^{mu <Y>^p} <Y>^r`
      and the Lean statement is the equivalent subtracted form `Psi(X) <= ... Psi(X-Y) ...`; they
      agree after `abel` and the subtracted form is the one every call site wants.
  - label: lem:P07-split
    source: p07-energy-linear-background
    declaration: symbolB_prod_le_of_bare
    status: proved
    divergence: the free-parameter form of the product multiplier rule, over bare
      hypotheses instead of the P01 hierarchy, as `rem:P07-unused-params` requires; the
      specialization to the moving frequency, which is `eq:P07-split` itself, is
      `LandauDamping.Background.sobolevGevreyWeight_split_onLine`.
  - label: def:P01-multipliers
    source: p01-bootstrap-norms
    declaration: symbolA
    status: proved
  - label: def:P01-multipliers
    source: p01-bootstrap-norms
    declaration: symbolB
    status: proved
  - label: lem:P01-symbol-domination
    source: p01-bootstrap-norms
    declaration: symbolB_zero_le
    status: proved
tags:
  - landau-damping
  - gevrey
  - symbols
  - domination
  - asymptotics
  - multiplier-algebra
  - peetre
---

# Scalar Gevrey symbols `A`, `B` (D2, scalar form)

Formalizes definition **D2** of the `p01-bootstrap-norms` packet in its *scalar*
(symbol) form only. The operator forms `A(t, ∇)`, `B(t, ∇)` on the mixed
carrier `𝕋^d × ℝ^d` are part of the deferred concrete representation (M009)
and are **not** built here (Q-LEAN-2). The scalar symbols are defined on the
coefficient-side mixed frequency space `ℤ^d × ℝ^d` via the mixed bracket
`⟨k,η⟩` of `AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket`
(reused, not rebuilt) and the Gevrey radius `λ` of `LandauDamping.Parameters`:

```
A(t; k, η) = exp(λ(t) · ⟨k,η⟩^s) · ⟨k,η⟩^σ
B(t; k, η) = ⟨k,η⟩ · A(t; k, η)   ( = exp(λ(t) · ⟨k,η⟩^s) · ⟨k,η⟩^(σ+1) ).
```

Real powers use `Real.rpow` with base `⟨k,η⟩ ≥ 1 > 0`.

## Main definitions

- `symbolA` — **D2**, the scalar symbol `A(t; k, η) = exp(λ(t) · ⟨k,η⟩^s) · ⟨k,η⟩^σ`.
- `symbolB` — **D2**, `B(t; k, η) = ⟨k,η⟩ · A(t; k, η)`.

## Main theorems

- `symbolB_eq` — the closed form `B = exp(λ(t) · ⟨k,η⟩^s) · ⟨k,η⟩^(σ+1)`.
- `symbolA_pos` — `0 < A`.
- `symbolB_pos` — `0 < B`.
- `symbolB_zero_le` — **MR3** (`lem:P01-symbol-domination`): at `t = 0`, `B(0; k, η) ≤ exp(λ₁ · ⟨k,η⟩^{s_∗}) · ⟨k,η⟩^{σ+b+5}`, the pointwise domination by the initial-data Gevrey weight. Factorized proof: the `exp` factor compares via `λ(0) < λ₁` and `s ≤ s_∗`; the `rpow` factor via `σ+1 ≤ σ+b+5` (needs only `b > -4`); both factors nonnegative.
- `mixedBracket_rpow_add_le` — **P03 M006(i)**: mixed-bracket `s`-power subadditivity `⟨k₁+k₂, η₁+η₂⟩^s ≤ ⟨k₁,η₁⟩^s + ⟨k₂,η₂⟩^s` for `0 ≤ s ≤ 1`, from the mixed triangle inequality raised to the monotone `s`-power then the bare-`ℝ` subadditivity `Real.rpow_add_le_add_rpow`.
- `symbolA_add_le` — **P03 M006(ii)**: the additive-split product bound `A(t; k₁+k₂, η₁+η₂) ≤ 2^(σ/2) · A(t; k₁, η₁) · exp(λ(t)·⟨k₂,η₂⟩^s) · ⟨k₂,η₂⟩^σ`, from M006(i) scaled by `λ(t) ≥ 0` plus the Peetre bound `CylinderFourier.mixedBracket_peetre` raised to the `σ`-power.
- `symbolA_prod_le` — **P03 M007 (eq:A-prodA)**: the split-shift product bound `A(t; k, η) ≤ 2^(σ/2) · A(t; k-ℓ, η-ξ) · exp(λ(t)·⟨ℓ,ξ⟩^s) · ⟨ℓ,ξ⟩^σ`, a reindexing of M006(ii) through the additive split `k = (k-ℓ)+ℓ`, `η = (η-ξ)+ξ`.
- `symbolB_eq_sobolevGevreyWeight` — `symbolB` **is** `AnalysisBase`'s `sobolevGevreyWeight` at Sobolev order `σ+1`; the two differ only by the order of the two factors. The bridge that lets P07's parameter-free statements be specialized to a caller holding an `LDParameters`.
- `sobolevGevreyWeight_prod_le_of_bare` — **`lem:P11-symbol-split` (`eq:P11-symbol-split`)** (P11 item 1): the Gevrey-Sobolev weight splitting rule at a **free** Sobolev order `r >= 0`, over every dimension pair `(d, n)`. This *generalizes* `symbolB_prod_le_of_bare` (the case `r = sigma+1`), so the repo carries one proof of the inequality instead of two. `N8` of the P11 source is binding here: there is one symbol class and three instances (the bootstrap `A`, the energy `B`, the data weight `D`), and the free order is what lets one lemma serve all three.
- `symbolB_prod_le_of_bare` — **`lem:P07-split` (`eq:P07-split`), free-parameter form** (P07 item 5): the same inequality as `symbolB_prod_le` but over bare `(σ, λ, s)` with exactly the four hypotheses it consumes (`0 ≤ σ`, `0 ≤ s ≤ 1`, `0 ≤ λ`), as `rem:P07-unused-params` requires — importing P01's hierarchy would make the statement strictly weaker than the mathematics.
- `symbolB_prod_le` — **P03 M007 (eq:A-prodB)**: the `symbolB = ⟨·⟩·A` variant `B(t; k, η) ≤ 2^((σ+1)/2) · B(t; k-ℓ, η-ξ) · exp(λ(t)·⟨ℓ,ξ⟩^s) · ⟨ℓ,ξ⟩^(σ+1)`. **Now a two-rewrite corollary of `symbolB_prod_le_of_bare`** through `symbolB_eq_sobolevGevreyWeight`, so the repo carries one proof of the inequality rather than two; the four sign hypotheses come from the hierarchy via `sigma_nonneg`, `s_pos`, `s_le_one`, `lam_pos`.

## Mathematical role

D2 (scalar symbols) and MR3 (pointwise symbol domination) of the
`p01-bootstrap-norms` packet: a representation-free scalar layer, with the
operator forms deferred to the concrete representation milestone M009.
Additionally hosts the **P03 infra A3a** (general product multiplier rule)
results of the `p03-gevrey-multiplier-algebra` packet: the `symbolA`/`symbolB`
additive-split and split-shift product bounds (M006, M007), the core scalar
multiplier-algebra estimates built on the native mixed-bracket Peetre/triangle
inequalities. This page's `source:` tracks the P03 M006/M007 results (the
`alignment:` headline); D2/MR3 are P01 labels and are documented above but not
separately aligned here (see `LandauDamping.Parameters`/`LandauDamping.Gevrey.Radius`
for the P01-sourced pages).

## Downstream users

The deferred initial-bound milestone M011 (not yet migrated) consumes
`symbolB_zero_le` (MR3) for the energy-half estimate `Ener_ε 0 ≤ ε₀`. The P03
A3a product bounds (`symbolA_prod_le`, `symbolB_prod_le`) feed the P03 Gevrey
multiplier algebra (scalar bracket-multiplier estimates), not yet migrated
into this repo.

## Compatibility notes

Imports `Mathlib`, `AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket`,
`AnalysisBase.Geometry.PeriodicBox`, and `LandauDamping.Parameters`. The
source states the symbols with `η : PDEGeometry.X n = Fin n → ℝ` (Mathlib sup
norm), forcing a coordinatewise bracket spelling; here `η : EuclideanSpace ℝ
(Fin n) = WithLp 2 (Fin n → ℝ)` and `CylinderFourier.mixedBracket k η =
√(1 + latticeNorm k ^ 2 + ‖η‖ ^ 2)` with `‖η‖` *being* the source's `|η|`.
Every statement is re-typed accordingly and otherwise verbatim. Lemma-name
map: `MixedFrequencyWeights.mixedBracket` → `CylinderFourier.mixedBracket`;
`MixedBracketGeometry.mixedBracket_add_le` → `CylinderFourier.mixedBracket_add_le`;
`MixedBracketGeometry.mixedBracket_peetre` → `CylinderFourier.mixedBracket_peetre`;
`MixedBracketGeometry.rpow_mono` → `Real.rpow_le_rpow` (Mathlib);
`MixedBracketGeometry.rpow_add_le` → `Real.rpow_add_le_add_rpow` (Mathlib).

This is a **verbatim port** of `PDE/Asymptotics/LandauDamping/GevreySymbols.lean`
at TestProject tag `phase4-reference`: statements and proofs verbatim modulo
the `η` re-typing and the lemma-name substitutions above.

## Deferred tasks

Operator forms `A(t, ∇)`, `B(t, ∇)` on the mixed carrier — deferred to M009
(concrete representation, pending the Q-LEAN-1 carrier decision). No
`sorry`/`admit`/`axiom`.
