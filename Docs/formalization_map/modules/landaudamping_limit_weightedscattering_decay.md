---
module_path: LandauDamping/Limit/WeightedScattering/Decay.lean
import_path: LandauDamping.Limit.WeightedScattering.Decay
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: prop:P15-scattering
    declaration: xscatNorm_le_decay
    status: partial
    divergence: "the source's scattering conclusion strengthened to a stretched-exponential rate
      `||f(t) - f_inf||_{X_scat} <= C eps0 e^{-g<t>^s}`, but only for `0 <= g <= lamInf`; the
      source's own display carries the prefactor `C_scat K_rho K_E eps0^2` (Finding M4) and no
      rate at all, and no ceiling on `g` is stated there because the source never needs one."
tags:
  - scattering
  - gevrey
  - decay
  - duhamel
  - cauchy-schwarz
  - r6
---

# R6 Stage 7 — the unweighted scattering difference decays stretched-exponentially

`PuncturedField.lean` produced the pointwise field bound with the factor `e^{−g⟨τ⟩^s}` for every
`0 ≤ g ≤ λ_∞`. This module runs that factor through the rest of `prop:P15-scattering`'s chain —
Cauchy–Schwarz, the Duhamel increment, the `t' → ∞` limit — and lands the hypothesis `hdecay` of
`Limit.xscatGevNorm_le_rate_of_decay` as a theorem.

## Main definitions

- `scatDecayConst` — `C_Duh·C(d,σ,C_W)·(∫_0^∞(1+τ)²⟨τ⟩^{−2b})^{1/2}·2K_ρ`, the constant of the decay bound before the factor `ε₀`. Fixed data only: no `t`, no `g`, no `ε₀`.

## Main theorems

- `jbr_le_jbr_of_le_nonneg` — `⟨t⟩ ≤ ⟨τ⟩` on the forward half-line.
- `field_L1_tail_le_decay` — `Limit.field_L1_tail_le` with the factor `e^{−g⟨t⟩^s}` pulled out.
- `scatIncrement_le_decay` — `Limit.scatIncrement_le` with the same factor, at the mode-sum
  envelope since 2026-09-06; see the compatibility note.
- `scatDecayConst_nonneg`.
- `scatIncrement_le_expDecay` — the increment in the shape `hdecay` wants: `C_dec·ε₀·e^{−g⟨t⟩^s}`.
- `xscatNorm_le_of_increment_bound` — a uniform forward-increment bound passes to the scattering profile, using only the two `Lp` clauses `Limit.scattering` exports.
- `xscatNorm_le_decay` — **`hdecay`, discharged** at every `0 ≤ g ≤ λ_∞`.

## Mathematical role

Two things make the chain go through with no loss.

**No `ε` is lost in `g`.** The tail integral is not estimated by pulling a polynomial out of a
stretched exponential; it is estimated by `e^{−g⟨τ⟩^s} ≤ e^{−g⟨t⟩^s}` for `τ ≥ t ≥ 0`, applied
*before* the Cauchy–Schwarz step. The constant comes straight out of the lower integral and the
remaining integral is the landed `scatWeightTail`. So the rate is `g` on the nose for every
`g ≤ λ_∞`, `g = λ_∞` included — no `g < λ_∞` epsilon appears anywhere.

**The `t' → ∞` limit is taken from outside `Limit.scattering`.** That theorem proves its own
quantitative clause inside its `Lp` construction, so a *new* increment bound cannot be read off it.
`xscatNorm_le_of_increment_bound` recovers the limit externally: the triangle inequality
`xscatNorm_add_le` against a far-away time `t'`, plus the fact that the `L²` distance from
`f(t')` to `f_∞` tends to `0`, which is one of the two `Lp` clauses R6 added to `scattering`.
Nothing about how `f_∞` was built is used, and `Limit.scattering` is not edited.

## Downstream users

`Limit/WeightedScattering/Close.lean`.

## Compatibility notes

Every `t ≥ 0`, at any `ScatteringData` bundle, for `0 ≤ g ≤ λ_∞`; the ceiling is inherited from
`Limit.field_le_streamNorm_decay` and is genuine (see that module's page). The cutoff is the
bundle's `N_scat` under its standing `hNscat : N_scat + 1 ≤ ⌊m⌋`.

⚠ **`scatIncrement_le_decay` was re-proved on 2026-09-06**, when
`Limit.ScatteringData.duhamelIncrement` was re-contracted against the mode-sum envelope
`Limit.streamFieldEnvelope` (register entry `MATH-P15-duhamel-F5`, trigger (b)). Its conclusion is
**unchanged**, at the same constant and the same ceiling; only the route is different — the
Cauchy–Schwarz step is now `Limit.envelope_L1_tail_le` with the exponential frozen at
`E = e^{−g⟨t⟩^s}` (still by `jbr_le_jbr_of_le_nonneg`, applied before the step, so the "no `ε`
lost in `g`" argument above is untouched). This module is the reason the re-contracted bundle
field carries the decay rate `g` at all: a `g`-free field would have left the whole
stretched-exponential chain unprovable. `field_L1_tail_le_decay` is retained as a landed statement
about the field in the source's own `W^{1,∞}` norm — it is no longer on this chain's path.

## Deferred tasks

None here. The ceiling `g ≤ λ_∞` is priced in
`Limit/WeightedScattering/Close.lean`; register entry `MATH-R6-unweighted-decay` records the
narrowed remainder (a comparison of the three radii, no analysis).
