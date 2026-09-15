---
module_path: LandauDamping/Gevrey/Commutator/Symbol.lean
import_path: LandauDamping.Gevrey.Commutator.Symbol
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p03b-commutator-field
alignment:
  - label: lem:B-path
    declaration: jbr_segment_hasDerivAt
    status: proved
    divergence: the C¹-and-derivative-formula clause; C¹ is delivered as an explicit
      HasDerivAt with a continuous derivative rather than as a ContDiff statement.
  - label: lem:B-path
    declaration: abs_jbr_segment_deriv_le
    status: proved
    divergence: the |d/dθ⟨W(θ)⟩| ≤ ‖Z‖ half of the lemma's derivative-bound clause.
  - label: lem:B-path
    declaration: abs_jbr_segment_deriv_le_jbr
    status: proved
    divergence: the ‖Z‖ ≤ ⟨Z⟩ weakening of the same clause, kept as a named
      corollary because downstream callers hold bracket rather than norm data.
  - label: eq:B-window
    declaration: abs_jbr_segment_sub_le
    status: proved
    divergence: the first half, |⟨W(θ)⟩ − P| ≤ ‖Z‖; proved without the support
      hypothesis the display assumes, so it is available more widely than stated.
  - label: eq:B-window
    declaration: jbr_segment_mem_window
    status: proved
    divergence: the second half, ⟨W(θ)⟩ ∈ [7P/8, 9P/8]; the support hypothesis is
      stated on ‖Z‖ rather than the display's ⟨Z⟩, which is the weaker requirement.
  - label: eq:B-profile
    declaration: symbolBE
    status: proved
  - label: eq:B-profile
    declaration: hProfile
    status: proved
    divergence: the scalar profile h_t of the display, carried with the Gevrey radius
      as a bare real parameter `lam` rather than as λ(t), so the module stays
      independent of Parameters' radius.
  - label: lem:B-core
    declaration: c0_pos
    status: proved
    divergence: the lower half of the lemma's "c₀ := s·8^{s−1} ∈ (0,1)" clause.
  - label: lem:B-core
    declaration: c0_lt_one
    status: proved
    divergence: the upper half of the same clause, via the packet-approved crude
      route c₀ ≤ s·1 = s < 1 rather than a sharp estimate.
tags:
  - gevrey
  - commutator
  - japanese-bracket
  - segment-derivative
  - rpow
  - tangent-bound
  - peetre
  - landau-damping
---

# Gevrey commutator — the E-symbol and the segment-derivative machinery

The derivative machinery behind `lem:B-core`. Four blocks: the affine segment (`lem:B-path`), the
E-symbol factored through a radial profile (`eq:B-profile`), the exponential-factor tangent bound
with its constant `c₀ = s·8^{s−1}`, and the θ-uniform pointwise bound on the profile derivative
that `Core` integrates.

## Why the profile factorization is the design decision

Writing `symbolBE = hProfile ∘ jbr` buys one specific thing: the profile is differentiable at
**every** `r > 0`, and `jbr ≥ 1 > 0` unconditionally, so `symbolBE_segment_hasDerivAt` needs **no
localization window and no parameter signs**. The window enters only later, in
`hProfileDeriv_le`. Differentiating the symbol directly would have entangled existence of the
derivative with the support condition.

## Main definitions

- `symbolBE` — the Gevrey E-symbol `B(W) = exp(λ⟨W⟩ˢ)·⟨W⟩^{σ+1}`, all powers `Real.rpow`.
- `hProfile` — the one-variable radial profile `h(r) = exp(λrˢ)·r^{σ+1}`.
- `hProfileDeriv` — the profile's derivative `exp(λrˢ)(λs·r^{σ+s} + (σ+1)r^σ)`, named so the
  bound below has a subject.
- `profileDerivConst` — `C_{s,σ} = (9/8)^{σ+1}·max(s, σ+1)`, preserved verbatim as the canonical
  constant of the core estimate.

## Main theorems

- `jbr_segment_hasDerivAt` — the chain-rule derivative along `θ ↦ Y + θ•Z`. Every `Y, Z, θ`, no
  hypotheses: the denominator is safe because `jbr ≥ 1`.
- `abs_jbr_segment_deriv_le` — the derivative factor is `≤ ‖Z‖`, by Cauchy–Schwarz plus
  `‖W‖ ≤ ⟨W⟩`. **Bounded by `‖Z‖`, not `⟨Z⟩`** — the sharper form is what `Core` spends.
- `abs_jbr_segment_deriv_le_jbr` — the `⟨Z⟩` weakening.
- `jbr_segment_mem_window` — the `[7P/8, 9P/8]` window for `θ ∈ [0,1]` under `‖Z‖ ≤ P/8`. The
  hypothesis is deliberately on `‖Z‖`; a caller holding `⟨Z⟩ ≤ P/8` supplies it via `norm_le_jbr`.
- `symbolBE_eq_hProfile_jbr` — the factorization, `rfl`.
- `hProfile_hasDerivAt` — `0 < r` is the only hypothesis and is essential (`Real.rpow` is not
  differentiable at `0` for general exponents); **no parameter signs**, which is what makes the
  segment derivative unconditional.
- `hProfileDeriv_nonneg` — nonnegativity for nonnegative parameters, which is what lets the
  absolute value drop out of `Core`'s FTC integrand.
- `symbolBE_segment_hasDerivAt` — the segment derivative of the symbol. Every `Y, Z, θ`, no window.
- `abs_jbr_segment_sub_le` — `|⟨Y+θ•Z⟩ − ⟨Y⟩| ≤ ‖Z‖`, **sharper than the window lemma**: no
  support hypothesis at all, only `θ ∈ [0,1]`. Both are used — the window for the polynomial
  factor, this for the exponential.
- `c0_pos`, `c0_lt_one` — `c₀ ∈ (0,1)`.
- `rpow_exp_arg_bound` — the tangent bound `rˢ ≤ Pˢ + c₀·bZˢ`. **The constant is
  `P`-independent**, which is the entire point: that is what makes the downstream bound θ-uniform,
  and `bZ ≤ P/8` is what converts the `P`-dependent tangent slope into a fixed constant.
- `hProfileDeriv_le` — the θ-uniform pointwise bound, stated in a **free scalar** `r` with the
  window as hypotheses precisely so `Core` can instantiate `r = ⟨Y+θ•Z⟩` and obtain a
  θ-independent right-hand side. `P > 0` is not assumed — it is recovered from `1 ≤ bZ ≤ P/8`.

## Migration notes

**Nothing is re-typed** — unusual for this migration. The source already works on
`EuclideanSpace ℝ (Fin n)` with a generic `n`, so there is no `X n`, no `latticeVecToX`, and no
`n = d` welding anywhere here. Statements and proofs are verbatim; only the imports narrow.

The source imports `MixedBracketGeometry`, which this module does not need: its two used symbols
(`mixedBracket_onLine_sq`, `one_le_latticeFreqSq`) are consumed only in the source's later B4/M004
blocks, which land in slice 4.

## Compatibility notes

- Imports `LandauDamping.Gevrey.Radius` only — which supplies `norm_le_jbr` and `abs_jbr_sub_le`,
  and transitively `Parameters` (`jbr`, `jbr_pos`, `one_le_jbr`) and the base's
  `GevreyScalarInequalities` (`rpow_concave_tangent_bound`).
- **`hProfileDeriv_le`'s `hlow` hypothesis is unused, and that is informative.** The lower window
  bound `(7/8)·P ≤ r` is never consumed: the polynomial factors need only `r ≤ (9/8)·P` and the
  exponential factor only `r ≤ P + nZ`. So **the pointwise bound does not actually require the
  lower half of the localization window** — the lemma is true without it. It is retained verbatim
  because the source states the full window and `Core` has `hwin.1` to hand, and because dropping
  a binder would change the declaration's type. This is the module's one
  `linter.unusedVariables` warning and it is deliberate. Same treatment as
  `GaussianSummation.l1_summand_le`'s unused `hC` in Stage 3.
- **No rows for the proof machinery**: `hProfileDeriv`, `hProfile_hasDerivAt`,
  `hProfileDeriv_nonneg`, `symbolBE_segment_hasDerivAt`, `symbolBE_eq_hProfile_jbr`,
  `profileDerivConst`, `rpow_exp_arg_bound`, `hProfileDeriv_le`. These are the *proof* of
  `lem:B-core`, which the packet gives as prose; only its displayed constant `C_{s,σ}` and its
  `c₀ ∈ (0,1)` clause are separately citable, and the constant is carried by `profileDerivConst`
  without a row of its own.
- **`lem:B-comm` is deliberately absent from this page**, and is *not* what this block proves —
  see the `Core` page, which records it `not-formalized`.
- **Verbatim port** of `PDE/Asymptotics/LandauDamping/GevreyCommutator.lean` lines 1–407 at
  TestProject tag `phase4-reference`, the first of four pieces the 960-line source splits into on
  its own `/-! ### -/` boundaries. All 17 declarations carried over under their own names, in
  source order.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The unused `hlow` binder above — worth revisiting as a genuine sharpening (the bound holds on
  `r ≤ (9/8)P` alone) rather than as lint.
