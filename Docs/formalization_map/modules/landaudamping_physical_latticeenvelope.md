---
module_path: LandauDamping/Physical/LatticeEnvelope.lean
import_path: LandauDamping.Physical.LatticeEnvelope
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - fourier-analysis
  - decay
  - uniqueness
  - physical-side
---

# The lattice envelope

## Main theorems

- `latticeBracket_pow_mul_norm_physCoeff_le` — **the envelope**:
  `⟨k⟩^{2N}·‖physCoeff u k ξ‖ ≤ (1+2d)^N·boxCoeffConst d·(∫‖u‖ + ∑_j∫‖∂_{x_j}^{2N}u‖)`,
  **uniformly in the velocity frequency `ξ`**, at the cost of *position* derivatives only.

## Mathematical role

`Limit.mixedBracket_pow_mul_norm_physCoeff_le` is the joint envelope in `⟨k,ξ⟩` and costs pure
derivatives in both variables — the position ones through `Limit.HasPositionMultiplierHyp`, whose
domination hypotheses are uniform in the position variable and which a finite-Sobolev competitor
cannot meet fibrewise. The competitor's electric field needs much less: its coefficients are read
on the characteristic line `ξ = t·k`, where `⟨k⟩ ≤ ⟨k,ξ⟩`, so decay in the lattice mode alone
suffices.

The route is three steps and no new analysis. `Limit.physCoeff_eq_velocityAnalysis_boxCoeff` turns
`physCoeff` into a single velocity transform of `v ↦ boxCoeff (u(·,v)) k`; the velocity transform
is bounded by the `L¹` norm of its argument with **no dependence on `ξ`**
(`Limit.norm_velocityAnalysis_le`); and inside the velocity integral the position-only coefficient
bound `Limit.latticeBracket_pow_mul_norm_boxCoeff_le` applies fibrewise. Fubini closes.

## Interval and regime

Every `d`, every `N` with `1 ≤ N`, every `k` and `ξ`; `u` fibrewise `C^{2N+1}` and `2π`-periodic in
position, with `u` and its `d` pure position derivatives of order `2N` jointly integrable on
`Q_d × ℝ^d` — hypotheses `LandauDamping/Physical/ClassPositionDeriv.lean` supplies from
`Limit.MemPhysHkEll`.

## Downstream users

The competitor's electric field: its coefficients `Limit.bareFieldCoeff W (a t 0) t l` carry the
kernel's `|l|^{-2}` and the density's `⟨l⟩^{-2N}`, which is what makes them `ℓ¹` and the field
bounded.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
