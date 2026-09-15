---
module_path: LandauDamping/Book/Independent/Weights.lean
import_path: LandauDamping.Book.Independent.Weights
namespace: LandauDamping.IndepMV
dependency_layer: HarmonicAnalysis
status: production
tags:
  - independent-comparator
  - fourier-multiplier
  - gevrey
  - mathlib-only
  - landau-damping
---

# The independent restatement's weights, from Mathlib alone

## Main definitions

- `IndepMV.freqSq`, `IndepMV.freqNorm`, `IndepMV.freqVec` — the frequency lattice `ℤ^d` read with its Euclidean `ℓ²` length `|k| = (∑ᵢ kᵢ²)^{1/2}`, and as a Euclidean vector so that `t·k` is expressible.
- `IndepMV.bracket`, `IndepMV.timeBracket` — the mixed Japanese bracket `⟨k,η⟩ = (1+|k|²+‖η‖²)^{1/2}` and `⟨t⟩ = (1+t²)^{1/2}`.
- `IndepMV.gevWeight`, `IndepMV.analyticWeight` — the Gevrey multiplier `e^{λ⟨k,η⟩^s}` and the homogeneous analytic multiplier `e^{λ‖η‖}` of the equilibrium display.
- `IndepMV.multiIdx`, `IndepMV.velMonomial` — `{α ∈ ℕ^d : |α| ≤ N}` as a `Finset`, and `v^α`.
- `IndepMV.gevMixedNorm`, `IndepMV.analyticVelNorm`, `IndepMV.fieldGevNorm` — the three weighted `L²` norms `thm:MV`'s displays are written in, read on a frequency-side representative.

## Main theorems

- `IndepMV.norm_freqVec`, `IndepMV.norm_smul_freqVec_sq`, `IndepMV.bracket_smul_freqVec` — the Euclidean reading of `k` has length `|k|`, and `⟨k, tk⟩ = (1 + (1+t²)|k|²)^{1/2}` is the symbol of the characteristic-line operator `⟨∇_x, t∇_x⟩`.
- `IndepMV.bracket_pos`, `IndepMV.one_le_bracket`, `IndepMV.bracket_sq`, `IndepMV.one_le_timeBracket`, `IndepMV.freqSq_nonneg`, `IndepMV.freqNorm_nonneg`, `IndepMV.gevWeight_pos`, `IndepMV.analyticWeight_pos` — positivity and the algebraic handle.
- `IndepMV.mem_multiIdx` — membership in the multi-index `Finset` is exactly `|α| ≤ N`.
- `IndepMV.gevMixedNorm_nonneg`, `IndepMV.analyticVelNorm_nonneg`, `IndepMV.fieldGevNorm_nonneg` — the three norms are nonnegative.
- `IndepMV.freqVec_apply` — the coordinate reading of `freqVec`.

## Mathematical role

First half of R10's independent comparator. Rebuilds, from `Mathlib` and nothing else, every
scalar object `cleanLD.tex`'s `thm:MV` needs to state its four displays, so that a reader can check
the public claim without learning `LDParameters`, `mixedBracket`, `sobolevGevreyWeight` or any
other object of this development.

### The conventions, fixed here

Position space is the `2π`-periodic box with characters `e^{ik·x}`, so `⟨∇_x⟩` has symbol `⟨k⟩`
with no `2π`; velocity space carries `e^{i⟪η,v⟫}`, so `⟨∇_v⟩` has symbol `⟨η⟩`, again with no
`2π`. Consequently `IndepMV.bracket` is exactly the symbol of `(1-Δ_x-Δ_v)^{1/2}`.

### Why a constant costs nothing and a `2π` in the exponent costs everything

Every display of `thm:MV` is either bounded by an existentially quantified constant (`δ₀`, `ε_*`,
`C`) or *defines* the quantity such a constant multiplies (`ε`). A fixed positive multiple of any
norm below is therefore absorbed on both sides of every inequality at once, which is why the norms
carry no normalising prefactor. A `2π` inside the exponential is absorbed by nothing, and it is
anisotropic — present in the velocity slot, absent in the position slot — so no rescaling of the
frequency variable repairs it. `Book/IndependentComparator.lean` proves the velocity convention
rather than asserting it, and exhibits the discrepancy.

## Downstream users

`LandauDamping/Book/Independent/Statement.lean`, `LandauDamping/Book/IndependentComparator.lean`.

## Compatibility notes

**This module imports `Mathlib` and nothing else, and no `LandauDamping.*` or `AnalysisBase`
import may be added to it.** That is the whole point of the file: the independence of the
comparator's statement side is checked literally, by reading the import list.

## Deferred tasks

None. The module is definitions plus their basic algebra; every declaration is proved.
