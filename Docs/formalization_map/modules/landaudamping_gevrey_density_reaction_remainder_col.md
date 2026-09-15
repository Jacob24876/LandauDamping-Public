---
module_path: LandauDamping/Gevrey/Density/Reaction/Remainder/Col.lean
import_path: LandauDamping.Gevrey.Density.Reaction.Remainder.Col
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p12-density-reaction-kernel
alignment:
  - label: lem:P12-rem-col
    declaration: exists_colBound_RemK
    status: partial
    divergence: existential constant — `B_R` of `eq:P12-rem-col` is not computed.
tags:
  - landau-damping
  - p12
  - gevrey
  - remainder-kernel
  - schur-column-bound
---

# The column supremum of the remainder kernel (`lem:P12-rem-col`)

## Main definitions
- `remTailConst` — `C₅` of `eq:P12-remconst2`, the normalized far-time integral
  `∫_0^∞ u^b e^{−γu^s} du`.

## Main theorems
- `integral_Ioi_rpow_mul_exp_scale` — the scaling law behind `eq:P12-tint`:
  `∫_0^∞ t^b e^{−γK^s t^s} dt = K^{−(b+1)}·∫_0^∞ u^b e^{−γu^s} du` for `K > 0`.
- `remTailConst_nonneg` — nonnegativity of `C₅`.
- `integral_far_time` — **`eq:P12-tint`**: `∫_0^∞ t^b e^{−γ⟨τ⟩^{-a}t^s} dt = ⟨τ⟩^{a(b+1)/s}·C₅`.
- `colgain_extraction` — the *far-time extraction* of `eq:P12-colgain`,
  `c₄τ^{s−a} ≤ γ⟨τ⟩^{-a}t^s` on `t ≥ max(2τ,1)`, with the source's `τ ≥ 1` and `τ < 1` sub-cases.
- `remPre_le_far` — `eq:P12-colgain` assembled: on the far range,
  `remPre ≤ √2^b·e^{−c₄τ^{s−a}}·(t^b·e^{−γ⟨τ⟩^{-a}t^s})`.
- `exists_remTauBound` — `max{M₂,M₃}` of `eq:P12-remconst2`: `⟨τ⟩^{a(b+1)/s}e^{−c₄τ^{s−a}}` is
  bounded uniformly over `τ ≥ 0`.
- `exists_colBound_RemK` — **`lem:P12-rem-col` (`eq:P12-rem-col`)**, P12 item 23: a constant
  `B ≥ 0` with `SchurTest.ColBound (RemK P P.s (cstar P.s) (thetazero P.s)) B`.

## Mathematical role
**This is not the row bound transposed.** `sec:P12-machine`(5) records what happened when a sibling
packet checked one direction and asserted the other, and the two directions genuinely differ. The
row's `τ`-integral is closed by the drift window everywhere; the column's `t`-integral is closed by
the drift window only on the near range `t ≤ max(2τ,1)`, and on the far range by the **gain**,
whose exponent must be split in half (`eq:P12-colgain`) — one half surviving for the `t`-integral,
the other extracted as a factor in `τ` alone.

The far range therefore needs two things the row never needs: the exponent bookkeeping
`eq:P12-tint`, proved here from the change of variables `t ↦ ⟨τ⟩^{-a/s}t`; and the far-time
extraction, whose `τ < 1` sub-case is one of only three uses of `s > a` in Layer D.

## Compatibility notes

**Two ranges, not three.** The source covers `[τ,∞)` by `[τ,2τ]`, `[2τ,∞)∩[0,1]` and
`[max(2τ,1),∞)`. Its first two are both closed by the `dt` drift window with the gain discarded and
the time weight bounded by `⟨t⟩ ≤ 2⟨τ⟩`; the source separates them only to write an explicit
constant. They are merged here into the single near range `[0,max(2τ,1))`, on which
`Density.remPre_le_near` applies. The far range is the source's (c) verbatim.

**The `|k|` decay of `eq:P12-tint` is discarded earlier than in the source.** The source carries
`|k|^{-(b+1)}` through the `t`-integral and then throws it away by `|k| ≥ 1`; here `|k|^s ≥ 1` is
used before the integral, so the `t`-integral is `k`-free. The `k`-sum is closed by the Gevrey
lattice tail `e^{−β_*|k−ℓ|^s}`, as in the row.

**`τ < 0` is a branch of the statement, not of the source.** `SchurTest.ColBound` quantifies over
every real `τ`, and at `τ < 0` the causal guard `τ ≤ t` is satisfied by every `t ≥ 0` — this is the
blueprint's F1-DEFECT. `Density.RemK` carries the `0 ≤ τ` guard in its own definition (decision
D1-A), so that branch is `0` by construction, exactly as `Echo.SchC` arranges for the reaction
kernel after the fact.

**The constant is existential.** `B_R = S₁(2^bW_* + 2^{b/2} + 2^{b/2}C₅max{M₂,M₃})` of
`eq:P12-rem-col` is not reproduced.

## Downstream users
`Gevrey/Density/Reaction/Remainder.lean` — `Density.exists_schurOperator_RemK` and
`Density.exists_schurOperator_norm_RemK` (P12 item 24).
