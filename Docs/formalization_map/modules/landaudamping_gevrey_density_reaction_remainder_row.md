---
module_path: LandauDamping/Gevrey/Density/Reaction/Remainder/Row.lean
import_path: LandauDamping.Gevrey.Density.Reaction.Remainder.Row
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p12-density-reaction-kernel
alignment:
  - label: lem:P12-rem-row
    declaration: exists_rowBound_RemK
    status: partial
    divergence: existential constant — the tex's `A_R = W_*S_1(2^{b/2}+2^b+M_1)` of
      `eq:P12-rem-row` is not computed. Otherwise exact, including the hypothesis ledger; only
      `a < s` is used, not `eq:P12-athreshold`.
tags:
  - landau-damping
  - p12
  - gevrey
  - remainder-kernel
  - schur-row-bound
---

# The row supremum of the remainder kernel (`lem:P12-rem-row`)

## Main theorems
- `exists_remPre_bound` — `eq:P12-rowtemplate`'s bracket, bounded by a single constant uniformly
  over `0 ≤ τ ≤ t` and over the mode `k`. Its three branches are the source's three time windows.
- `exists_rowBound_RemK` — **`lem:P12-rem-row` (`eq:P12-rem-row`)**, P12 item 22: a constant
  `A ≥ 0` with `SchurTest.RowBound (RemK P P.s (cstar P.s) (thetazero P.s)) A`.

## Mathematical role
The source proves `eq:P12-rem-row` by the template `eq:P12-rowtemplate`: on any `I ⊆ [0,t]`,

    ∑_{ℓ≠0} ∫_I Rem(t,τ,k,ℓ) dτ ≤ (sup_{τ∈I} ⟨t⟩^b⟨τ⟩^{-b}e^{−θ₀Δ⟨K⟩^s})·W_*·S₁,

and then bounds the bracket on `0 ≤ t ≤ 1`, on `t > 1, τ ∈ [t/2,t]` and on `t > 1, τ ∈ [0,t/2)`.
Here those three windows are discharged inside the single scalar lemma `exists_remPre_bound`, so
the template is applied once, on the whole of `[0,∞)`. That is legitimate precisely because the
row's `τ`-integral is closed by the drift window and not by the gain; the column direction cannot
be organized this way, which is why `Reaction/Remainder/Col.lean` is a separate argument and not a
transpose of this one.

The far window `t > 1, 2τ < t` is where the gain is spent: `timegap_far_of_t` gives
`Δ ≥ c₂⟨t⟩^{-a}`, `⟨K⟩ ≥ ⟨t⟩` (`CylinderFourier.jbr_le_mixedBracket_onLine`) gives
`θ₀Δ⟨K⟩^s ≥ θ₀c₂⟨t⟩^{s−a}`, and `Echo.pow_mul_exp_neg_rpow_bounded` makes
`⟨t⟩^b e^{−θ₀c₂⟨t⟩^{s−a}}` bounded. This is the source's `M₁`, and it is the **only** place
`a < s` enters the row bound.

## Compatibility notes

**Only `a < s` is used — the hypothesis ledger of `rem:P12-rem-ledger`.** `|ℓ| ≥ 1`: the window
bound and `1/|ℓ| ≤ 1`. `|k| ≥ 1`: `⟨K⟩ ≥ ⟨t⟩`. `λ` nonincreasing: only through `Δ ≥ 0`.
`λ_∞ > 0`: `lem:P12-driftsplit`, and only there. `s ≤ 1`: the half-bracket inequality and the
lattice tail. `s > a`: `M₁`, and nothing else. `b > 6`: not used beyond `b ≥ 0`. `σ`, `ε`, `T`: not
used at all. In particular the theorem carries `has : P.a < P.s` and **not** Echo's sharper
`P.a < (3s−1)/2`.

**`t < 0` is a branch of the statement, not of the source.** `SchurTest.RowBound` quantifies over
every real `t`; at `t < 0` every `τ` in the integration domain `Set.Ici 0` fails the kernel's guard
`τ ≤ t`, so the mass is `0`. Unlike `Echo.Sch`, `Density.RemK` carries the `0 ≤ τ` half of the
guard in its own definition (decision D1-A), so no `Echo.SchC`-style wrapper layer is needed.

**The constant is existential.** `A_R = W_*S₁(2^{b/2}+2^b+M₁)` of `eq:P12-rem-row` is not
reproduced; what is reproduced, and what the Schur test needs, is that `A` is bound outside `t` and
`k`.

## Downstream users
`Gevrey/Density/Reaction/Remainder.lean` — `Density.exists_schurOperator_RemK` and
`Density.exists_schurOperator_norm_RemK` (P12 item 24).
