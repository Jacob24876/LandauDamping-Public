---
module_path: LandauDamping/Physical/CompetitorFieldSummable.lean
import_path: LandauDamping.Physical.CompetitorFieldSummable
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - fourier-analysis
  - decay
  - electric-field
  - uniqueness
  - physical-side
---

# The competitor's field coefficients are `ℓ¹`

## Main theorems

- `exists_latticeEnvelope_of_memPhysHkEll` — the lattice envelope at a member of the physical
  class, with the constant bound **before** the mode and the velocity frequency.
- `summable_norm_bareFieldCoeff_of_memPhysHkEll` — **the `ℓ¹` bound**: the field's Fourier
  coefficients `Limit.bareFieldCoeff W (physCompetitorFamily u 0) t · j` are absolutely summable.

## Mathematical role

`Limit.summable_norm_bareFieldCoeff` is the landed `ℓ¹` bound and it hypothesises **mixed Gevrey
decay**, which a finite-Sobolev competitor has none of. This is the polynomial replacement, and it
needs nothing but the source's own kernel hypothesis and the physical class:

- the kernel contributes `C_W·|l|^{-2}` — `cleanLD.tex`'s displayed `|Ŵ(k)| ≤ C_w|k|^{-2}`;
- the field symbol contributes `|l_j| ≤ |l|`;
- the density contributes `⟨l⟩^{-2N}` from `Limit.latticeBracket_pow_mul_norm_physCoeff_le`,
  **uniformly in the velocity frequency** — which is exactly what lets it be read on the moving
  line `η = t·l` where `Limit.bareTrace` evaluates it. A bound that degraded with `ξ` would be
  useless here, since `ξ = t·l` grows with the mode.

Off the zero mode the three multiply to `C·⟨l⟩^{-2N}`; at the zero mode the coefficient vanishes
identically, the symbol carrying the factor `l_j`. The lattice `p`-series
(`Limit.summable_latticeBracket_npow_inv`) closes it at `d < 2N`, and the two spare powers
`|l|^{-1}` from the kernel are simply discarded — the bound does not need them.

## Interval and regime

Every `d`, every `t`, every component `j`; `N` with `1 ≤ N`, `d < 2N`, and the class orders
`2N + 1 ≤ K`, `d < 2L`. The kernel hypothesis is the source's own, read at `gamma = 1`. No
smallness, no Gevrey, no `ε`.

## Downstream users

Layer D's equation: `Limit.physCoeff_physicalField_mul` and
`Limit.physCoeff_physicalField_shearDot` (`Physical/CoeffShear.lean`) both take this `ℓ¹` bound as
their hypothesis `hE`, and it is what makes the interchange of the lattice sum with the coefficient
integral legitimate.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
