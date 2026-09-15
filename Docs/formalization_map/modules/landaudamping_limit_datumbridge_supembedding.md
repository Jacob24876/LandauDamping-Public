---
module_path: LandauDamping/Limit/DatumBridge/SupEmbedding.lean
import_path: LandauDamping.Limit.DatumBridge.SupEmbedding
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - datum-bridge
  - sobolev-embedding
  - gevrey
---

# The datum bridge, Layer A — one embedding, both envelopes

## Main theorems

- `one_le_mixedBracket_of_nonneg` — `1 ≤ ⟨k,η⟩`, the fact both envelope extractions spend.
- `exp_le_sobolevGevreyWeight` — the Gevrey factor of `Ψ_{r,μ,p}` alone is at most the whole
  weight, at `0 ≤ r`.
- `rpow_le_sobolevGevreyWeight` — the Sobolev factor at any order `q₀ ≤ r` is at most the whole
  weight, at `0 ≤ μ`.
- `integrable_weighted_fibre_of_sq` — the Cauchy–Schwarz step that buys the `S3` bundle's `L¹`
  clause from the `L²` one, costing `ρ` Sobolev orders and **no** radius.
- `weightedSup_le_of_fibre_data` — **the datum bridge's engine**: `lem:P11-sup` composed with
  `FieldTrace.s3RegX_weightMul_of_fibre_bounds`, with a mode-uniform right-hand side.

## Mathematical role

`FieldTrace.fiber_sup_le_moment_sum` (`lem:P11-sup`) turns `L²` control of a velocity-moment
family's weighted fibres into a *pointwise* bound on its zeroth member, at any Sobolev–Gevrey
weight `Ψ_{r,μ,p}(k,η) = ⟨k,η⟩^{r}e^{μ⟨k,η⟩^{p}}` with `p ≤ 1`, and with a constant
`C_sup(d,q,μ,p,r)` that does not depend on the mode. Its one hypothesis that is not fibre data —
the `S3RegX q` bundle of the weighted fibre — is supplied by
`FieldTrace.s3RegX_weightMul_of_fibre_bounds` from the *same* fibre data, **at the same weight**.
So no radius is spent, unlike the equilibrium bridge's
`Limit.s3RegX_weight_mul_momentFamilyOfProfile` route, which needs `lam < lam0`.

Because `⟨k,η⟩ ≥ 1`, the resulting weighted bound dominates each factor of the weight separately
(`exp_le_sobolevGevreyWeight`, `rpow_le_sobolevGevreyWeight`), so a single application produces
both of this repository's envelope predicates: the Gevrey one `Limit.GevData` asks for and the
polynomial one `Limit.MomentData` asks for. Those two comparisons are the only export this layer
needs — `Limit.PhysicalInitialDatum.gevBound` and `.envBound` apply them directly to the engine's
conclusion, so no packaged `GevBound`/`EnvBound` corollary is kept here.

## Downstream users

`LandauDamping/Limit/DatumBridge/Datum.lean` (the only consumer today) runs the engine once, at
`(μ, p) = (λ₁, s)` and the reduced order `Limit.datumEmbedOrder d r`.

## Deferred tasks

`weightedSup_le_of_fibre_data` and `integrable_weighted_fibre_of_sq` mention no Landau-damping
object and belong beside `Base/GevreySymbol/MomentSup.lean`; register entry
`PROM-R10-datum-sup-composite` records that the move is not a namespace change, because
`integrable_weighted_fibre_of_sq` additionally spends the paper-layer
`Limit.integrable_mixedBracket_rpow_neg_order`.
