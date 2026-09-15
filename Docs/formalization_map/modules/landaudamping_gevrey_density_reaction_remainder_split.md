---
module_path: LandauDamping/Gevrey/Density/Reaction/Remainder/Split.lean
import_path: LandauDamping.Gevrey.Density.Reaction.Remainder.Split
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p12-density-reaction-kernel
alignment:
  - label: lem:P12-driftsplit
    declaration: driftsplit
    status: proved
tags:
  - landau-damping
  - p12
  - gevrey
  - remainder-kernel
  - phase-mixing
---

# The drift split and the shared base of Layer D

## Main definitions
- `betastar`, `remC2`, `remGamma`, `remC4` — the four constants of `def:P12-remconst` that survive
  into a Lean statement: `β_* = c_*λ_∞/2`, `c₂ = c₁/(2√2)` with the P03 time-gap constant
  `c₁ = aδ/4`, `γ = θ₀c₂/2`, and `c₄ = γ2^{-a/2}`.
- `remPre` — the time-weight-times-gain factor `(⟨t⟩^b/⟨τ⟩^b)·e^{−θ₀Δ(t,τ)⟨k,kt⟩^s}` of
  `eq:P12-rowbase`, i.e. exactly the quantity `eq:P12-rowtemplate` bounds on each time window.

## Main theorems
- `betastar_pos`, `remC2_pos`, `remGamma_pos`, `remC4_pos` — positivity of the four constants.
- `driftsplit` — **`lem:P12-driftsplit` (`eq:P12-driftsplit`)**, P12 item 21:
  `e^{−cλ(τ)⟨k−ℓ, kt−ℓτ⟩^s} ≤ e^{−β_*|k−ℓ|^s}·e^{−β_*‖kt−ℓτ‖^s}`.
- `remPre_nonneg`, `RemK_le_remPre_mul`, `kernelE_RemK_eq_zero` — nonnegativity of the prefactor,
  the pointwise majorant `eq:P12-rowbase`, and the vanishing of the kernel off its support.
- `jbr_le_jbr_of_le`, `jbr_le_two_mul_jbr`, `jbr_le_sqrt_two`, `one_le_jbr_rpow_b` — the
  elementary `⟨·⟩` comparisons the five time cases run on.
- `jbr_le_two_mul_jbr_near` — `⟨t⟩ ≤ 2⟨τ⟩` on the near region `t ≤ 1 ∨ t ≤ 2τ`, the one
  comparison both near windows reduce to.
- `gain_nonneg` — `Δ(t,τ) ≥ 0` on `0 ≤ τ ≤ t`, the only use Layer D makes of `λ` being
  nonincreasing.
- `remPre_le_near` — the near-window bound `remPre ≤ 2^b`, carrying the first two cases of
  `lem:P12-rem-row` and cases (a)+(b) of `lem:P12-rem-col` at once.
- `timegap_far`, `timegap_far_of_t` — the P03 time gap on the far region `t ≥ max(2τ,1)`, in the
  column's form `Δ ≥ c₂⟨τ⟩^{-a}` and the row's weaker `Δ ≥ c₂⟨t⟩^{-a}`.
- `summable_exp_neg_latticeNorm_comp`, `tsum_exp_neg_latticeNorm_comp_le` — `lem:P12-lattice`
  after the reindexing, along an arbitrary injection of the nonzero modes into `ℤ^d`.
- `injective_sub_right`, `injective_sub_left` — the two injections it is instantiated at,
  `ℓ ↦ k−ℓ` (row) and `k ↦ k−ℓ` (column).

## Mathematical role
`sec:P12-remainder` opens by declaring Layer D self-contained: it uses the bracket lemmas, the
exp/poly integrals, the Gevrey lattice tail, the drift window and the P03 time gap, and nothing
else — no echo geometry, no amplitude comparability, no resonant core, and no use of
`eq:P12-athreshold` beyond `a < s`. This module holds the parts of that toolkit the row bound
(`Reaction/Remainder/Row.lean`) and the column bound (`Reaction/Remainder/Col.lean`) share.

`driftsplit` is the load-bearing one. It is **the only place `λ_∞ > 0` is spent** in the whole of
Layer D (`rem:P12-rem-ledger`): it is the phase-mixing input, and it is why the Gevrey radius may
not be allowed to decay to `0`. Everything downstream sees only the two factored exponentials
`e^{−β_*|k−ℓ|^s}` (summed over the lattice) and `e^{−β_*‖kt−ℓτ‖^s}` (integrated by the drift
window).

## Compatibility notes

**The reindexing is an injection, not a bijection.** The source reindexes `ℓ ↦ m = k−ℓ` as a
bijection of `ℤ^d` and then enlarges the index set. Here the sum runs over the *nonzero* modes
`SchurTest.Lat d` from the start, so the two steps merge into one comparison along an injection
into `ℤ^d`, discharged by `Summable.tsum_le_tsum_of_inj` against the landed
`Echo.echoLatConstD`.

**`driftsplit` keeps two hypotheses it does not consume.** `hs1 : s ≤ 1` is the source's, because
`lem:P12-bracket`(vi) is stated for `s ≤ 1`; the landed Lean bracket lemma
`Echo.half_add_rpow_le_mixedBracket_rpow` needs only `0 ≤ s`. `hτ : 0 ≤ τ` is likewise the
source's, and `lamInf_lt_lam` holds at every real `τ`. Both are kept so that the Lean statement is
the source's statement, and `linter.unusedVariables` is switched off for that declaration alone.

**The near window is stated with `2^b`, not `2^{b/2}`.** The source's first row case gives
`2^{b/2}` and its second gives `2^b`; `remPre_le_near` merges them at the larger constant, which
costs nothing because every constant in this packet is existential.

## Downstream users
`Gevrey/Density/Reaction/Remainder/Row.lean` (P12 item 22) and
`Gevrey/Density/Reaction/Remainder/Col.lean` (P12 item 23).
