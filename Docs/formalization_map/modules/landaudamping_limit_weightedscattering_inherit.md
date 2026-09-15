---
module_path: LandauDamping/Limit/WeightedScattering/Inherit.lean
import_path: LandauDamping.Limit.WeightedScattering.Inherit
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: gevreyNormBAt_le_of_tendsto_eLpNorm
    status: partial
    divergence: "the inheritance step alone -- that the scattering profile satisfies the same
      uniform Gevrey bound its approximants do, by lower semicontinuity of `weightedCoeffSq` under
      `L^2` convergence. The source asserts the profile's regularity as part of its conclusion
      rather than as a separate lemma."
tags:
  - scattering
  - gevrey
  - weighted-norm
  - landau-damping
  - r6
---

# R6 Stage 1 — inheriting a weighted bound through an `L²` limit

The scattering clause produces its limit profile as an `L²` limit of the time slices `u(t)` and
then asserts that the *Gevrey-weighted* bound enjoyed by every slice is enjoyed by the limit.
Nothing in `L²` convergence transports a weighted bound directly — the weight `e^{λ⟨k,η⟩^s}` is
unbounded, so `𝓜(W, ·)` is **not** `L²`-continuous. It is `L²`-lower semicontinuous, and that is
what the source's inheritance step uses.

## Main theorems

- `weightedCoeffSq_le_of_tendsto_eLpNorm` — `L²`-lower semicontinuity of `𝓜(W, ·)`: if `g n → glim` in `L²(coeffMeasure d d)` and `𝓜(W, g n) ≤ C` for every `n`, then `𝓜(W, glim) ≤ C`. Arbitrary mixed weight with per-`k` measurable slices, arbitrary `C : ℝ≥0∞`, no finiteness hypothesis on either side.
- `gevreyNormBAt_le_of_tendsto_eLpNorm` — the same at the carrier this packet uses, returning **both** the `ℝ≥0∞` bound (hence `weightedCoeffSq … glim ≠ ⊤`) and the real bound `gevreyNormBAt P lamHi glim ≤ M`.

## Mathematical role

Theorem 1 is Fatou's lemma along an a.e.-convergent subsequence: `L²`-convergence gives
convergence in measure (`tendstoInMeasure_of_tendsto_eLpNorm`), convergence in measure gives an
a.e.-convergent subsequence (`TendstoInMeasure.exists_seq_tendsto_ae`), and `lintegral_liminf_le'`
dominates the limit's functional by the `liminf` of the subsequence's, which is `≤ C` termwise.
The route through a subsequence is **not** a weakening: the conclusion mentions no subsequence.

Theorem 2 is the project-level corollary. Because `gevreyNormBAt` is `toReal`-valued and
`ENNReal.toReal ⊤ = 0`, a real bound on the *approximants* says nothing without a finiteness
guard, so `hfin` is a genuine hypothesis on the approximating sequence — but **not** on the limit,
whose finiteness is a *conclusion*. The `ℝ≥0∞` conjunct is returned alongside the real one for
exactly that reason: consumers need `weightedCoeffSq … glim ≠ ⊤` downstream and it is not
recoverable from the real bound alone.

Nothing here constrains `λ`, `s`, `σ` or the dimension. The one regime hypothesis is `0 ≤ M` in
Theorem 2, which is what makes `√(M²) = M`.

## Downstream users

`Limit/WeightedScattering/Assembly.lean` (via `gevreyNormBAt_lamInf_le_of_scattering`, which runs
the inheritance along the integer times `t = n`).

## Compatibility notes

The `ℝ≥0∞` convergence clause consumed here is the one R6 added to `Limit.scattering`; see the
`## Compatibility notes` of `landaudamping_limit_scattering.md`.

## Deferred tasks

- **Promotion.** `weightedCoeffSq_le_of_tendsto_eLpNorm` is general-purpose infrastructure and
  belongs in `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/`, next to its two inputs
  (`CoeffSq.lean` supplies `weightedCoeffSq_eq_lintegral`, `FrequencySplit.lean` the
  a.e.-measurability idiom reused verbatim). It mentions no Landau-damping object: only
  `MixedWeight`, `coeffMeasure` and `eLpNorm`. It is landed here only because this packet needed it
  before the sibling repo could take a promotion. Register entry `PROM-R6-weighted-lsc` in
  `_formalization/deferrals.yaml` tracks the promotion.
- `gevreyNormBAt_le_of_tendsto_eLpNorm` is genuinely project-level — it names `LDParameters` and
  `gevreyNormBAt` — and stays here.
