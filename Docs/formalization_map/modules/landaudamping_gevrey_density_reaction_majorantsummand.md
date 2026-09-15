---
module_path: LandauDamping/Gevrey/Density/Reaction/MajorantSummand.lean
import_path: LandauDamping.Gevrey.Density.Reaction.MajorantSummand
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p12-density-reaction-kernel
tags:
  - landau-damping
  - p12
  - gevrey
  - reaction-kernel
  - pointwise-majorant
---

# The collected factor and the per-`ℓ` integrand bound of `lem:P12-majorant`

## Main definitions
- `reactionKer` — the real `(t,τ,k,ℓ,w)` factor Step 7 collects,
  `(⟨t⟩^b/⟨τ⟩^b)·[ |k·ℓ|/|ℓ|²·(t−τ) + ‖w‖/|ℓ| ]·e^{−c_*λ(τ)⟨M'⟩^s}·e^{−θ₀Δ(t,τ)⟨K⟩^s}`, stated on
  plain `LatticeVec`.

## Main theorems
- `reactionKer_nonneg` — nonnegativity of the collected factor on its support `0 ≤ τ ≤ t`.
- `enorm_summand_HL_le` — **the per-`ℓ` integrand bound**: at fixed `(τ, ξ, ℓ)` with `w = kt − ξ`,
  the weighted modulus of `eq:P12-THL`'s `ℓ`-summand is at most
  `C₁·e^{μ_*⟨w⟩^s}⟨w⟩^σ·reactionKer(t,τ,k,ℓ,w)·ϱ(τ,ℓ)·Φ^♯(τ,k−ℓ)`.

## Mathematical role
This is Step 6 of `lem:P12-majorant` (`eq:P12-prefactor`, i.e. `Density.prefactor_le`) composed
with Steps 2–5 (`Density.majorant_core`), `FieldTrace.sepsSymbol_le_one` and
`Density.le_Phisharp`. The output is a single `ℓ`-summand of the majorant, so the `ℓ`-sum
reassembles by `ENNReal.tsum_le_tsum` and `ENNReal.tsum_mul_left`.

`reactionKer` is defined here rather than in `Reaction/Majorant.lean` because nothing in this module
needs either kernel: recognising it as `Sch^{θ₀}_{c_*} + ‖w‖·Rem` is Step 7
(`Density.reactionKer_eq`), and keeping the two apart lets the amplitude split of
`eq:P12-prefactor` be stated once, in the shape the `ℓ`-sum of `def:P12-THL` meets it in.

## Compatibility notes

**Correction C6 is the one hypothesis.** `hW` is `|Ŵ(ℓ)| ≤ C_W'|ℓ|^{-2}` (`eq:P12-HW`), strictly
stronger than P11's `eq:P11-HW`; it is named and explicit, never standing. P11 already assumes it
for its repair term, so nothing new enters the packet system.

**P11's prefactor route must not be substituted.** `rem:P12-prefactor-alt`:
`Density.norm_sub_smul_le_two_mul` (P11's `‖ξ−τk‖ ≤ 2⟨L⟩⟨M⟩`) is strictly worse near the diagonal
on the `HL` region — at `ℓ = k`, `τ ↑ t` it tends to `⟨t⟩/|k|` while the true amplitude tends to
`0` — and the resulting kernel has an unbounded row sum.

**The region is discarded only after Step 4.** Off `HLregion` the summand is `0` and the bound is
trivial; on it, `Density.transfer_HL` is what consumes the region, and nothing after Step 4 needs
it.

**No `alignment:` rows.** Both declarations are proof steps of `lem:P12-majorant`, whose row lives
on `Gevrey/Density/Reaction/Majorant.lean` against `THL_majorant_le`.

## Downstream users
`Gevrey/Density/Reaction/Majorant.lean` — `Density.reactionKer_eq` (Step 7) and
`Density.THL_majorant_le` (P12 item 20).
