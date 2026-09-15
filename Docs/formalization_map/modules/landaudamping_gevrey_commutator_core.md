---
module_path: LandauDamping/Gevrey/Commutator/Core.lean
import_path: LandauDamping.Gevrey.Commutator.Core
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p03b-commutator-field
alignment:
  - label: lem:B-core
    declaration: symbolBE_commutator_core
    status: proved
    divergence: the Gevrey radius is a bare real parameter `lam` with 0 ≤ lam rather
      than λ(t), so the estimate is stated for every nonnegative radius instead of
      only along the packet's radius; the constants C_{s,σ} and c₀ and the whole
      multiplicative shape are verbatim.
tags:
  - gevrey
  - commutator
  - ftc
  - interval-integral
  - rpow-absorption
  - japanese-bracket
  - landau-damping
---

# Gevrey commutator — the FTC bound and the commutator core (`lem:B-core`)

Two declarations, the load-bearing pair of the P03-B packet. `Symbol` supplied a θ-**uniform**
pointwise bound on the segment derivative; this module spends it twice — once to turn the symbol
increment into an integral and bound it, once to fold that bound back into the symbol itself.

## The absorption is an identity, not an estimate

The final step looks like it must lose a constant, and does not. With `P = ⟨Y⟩ > 0`, the rpow
identities `P^{σ+s} = P^{σ+1}/P^{1−s}` and `P^σ = P^{σ+1}/P` give

    (λ/P^{1−s} + 1/P) · P^{σ+1}  =  λ·P^{σ+s} + P^σ

**exactly**. So the polynomial factor of the pointwise bound *is* the absorption coefficient times
`⟨Y⟩^{σ+1}`, and folding it into `symbolBE Y = exp(λ⟨Y⟩ˢ)·⟨Y⟩^{σ+1}` is free. The only inequality
spent in the absorption step is the final `‖Z‖ ≤ ⟨Z⟩`.

## Main theorems

- `abs_symbolBE_sub_le` — **the FTC bound.** The segment derivative is continuous, hence
  interval-integrable, so `intervalIntegral.integral_eq_sub_of_hasDerivAt` represents the increment
  as an integral over `[0,1]`; the integrand is bounded pointwise by `‖Z‖ ·` the θ-independent
  `hProfileDeriv_le`, and `intervalIntegral.norm_integral_le_of_norm_le_const` closes it.
  **Interval length `1` is doing real work**: that bound carries a factor of the interval length,
  so on `[0,1]` the pointwise bound passes through unscaled.
- `symbolBE_commutator_core` — **`lem:B-core`**, the commutator core estimate:
  `|B(X) − B(Y)| ≤ C_{s,σ}⟨Z⟩(λ/⟨Y⟩^{1−s} + 1/⟨Y⟩)·exp(c₀λ⟨Z⟩ˢ)·B(Y)`. The multiplicative form is
  what makes it usable: the right side is the symbol times a factor that is **small when `⟨Y⟩` is
  large**, since `λ/⟨Y⟩^{1−s} + 1/⟨Y⟩ → 0`. That high-frequency decay is the point of the block.

## Compatibility notes

- Imports `LandauDamping.Gevrey.Commutator.Symbol` only.
- **Nothing is re-typed**, as in `Symbol`: generic `n` on `EuclideanSpace ℝ (Fin n)`, no lattice
  slot, no `n = d` welding. Statements and proofs verbatim.
- **The source misattributes this estimate, and the correction matters.** Its docstrings cite
  `lem:B-comm` for the core estimate — five times across the file, and never `lem:B-core`. But
  reading both statements in `P03_infra_B_commutator_field.tex` at TestProject tag
  `phase4-tex-sources`: `lem:B-core` is *exactly* what `symbolBE_commutator_core` proves, constants
  and shape included, whereas **`lem:B-comm` is a strictly stronger, separate result** — the
  "factor-free" bound, which additionally assumes `λ(t) ≥ λ∞ > 0`, fixes `c ∈ (c₀,1)`, and absorbs
  the `C_{s,σ}⟨Z⟩` prefactor into the exponential by upgrading `c₀` to `c`. Recording the source's
  citation as-is would have claimed a result this repo does **not** prove, and the stronger one at
  that. Rows corrected: `lem:B-core` `proved`, `lem:B-comm` `not-formalized`.
- **The radius is a bare parameter.** The packet states `lem:B-core` along the Gevrey radius
  `λ(t)`; the Lean takes `lam : ℝ` with `0 ≤ lam`. That is a generalization, not a weakening — the
  packet's instance is the case `lam = lam P t` — and it keeps the module independent of
  `Parameters`. Recorded as the row's `divergence:` because the statement is literally different.
- **No row for `abs_symbolBE_sub_le`.** It is the FTC step inside `lem:B-core`'s proof, which the
  packet gives as prose with no separate display. Recording it against `lem:B-core` a second time
  would repeat the same correspondence without adding fidelity information.
- **`lem:B-comm` is not this module's, but it *is* formalized — see the `FieldBridge` page.** This
  page briefly carried a `not-formalized` row for it, written during slice 3 when no declaration for
  it existed. That was accurate then and stale one slice later:
  `FieldBridge.abs_symbolB_sub_commutator_absorbed_le` is exactly the factor-free bound, absorbing
  the `C_{s,σ}⟨Z⟩` prefactor into the exponential at the cost of `c₀ → c` and a `λ_∞`-dependent
  constant. The row has moved there as `proved`; what this module proves remains `lem:B-core`, which
  keeps the prefactor explicit.
- **Verbatim port** of `PDE/Asymptotics/LandauDamping/GevreyCommutator.lean` lines 408–564 at
  TestProject tag `phase4-reference`, the second of four pieces. Both declarations carried over
  under their own names.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`lem:B-comm` (the factor-free bound) is not formalized.** Closing it needs the `λ∞` lower bound
  from `ass:P01-params`, a choice of `c ∈ (c₀,1)`, and the absorption of `C_{s,σ}⟨Z⟩` into
  `exp(cλ⟨Z⟩ˢ)` — which is where the packet's `rem:B-skip-absorb` remark lives. It is the natural
  next step above this module, and nothing downstream in Stage 4 needs it.
