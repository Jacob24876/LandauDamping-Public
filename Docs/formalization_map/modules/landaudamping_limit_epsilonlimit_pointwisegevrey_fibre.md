---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseGevrey/Fibre.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseGevrey.Fibre
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - epsilon-limit
  - weighted-l2
  - fibre
  - gevrey
---

# The weighted fibre of `weightedCoeffSq`, at a general mixed weight

## Main definitions

- `weightedFibreSq` — the `W`-weighted fibre `L²` mass `∫_η (W(k,η)·‖b(k,η)‖)² dη` of a mixed coefficient field at one lattice mode. At `W = ⟨k,·⟩^P` this is the landed `Limit.fibreSq`.

## Main theorems

- `weightedFibreSq_def`, `weightedFibreSq_nonneg` — the unfolding and its unconditional nonnegativity (the integrand is a square, and a Bochner integral of a nonnegative function is nonnegative even where the function is not integrable).
- `lintegral_weightedFibre_le` — the `k`-th fibre of `weightedCoeffSq` is at most the whole, because the lattice slot of `coeffMeasure` carries **counting** measure and the functional is a `tsum` of nonnegative terms.
- `lintegral_weightedFibre_eq` — at a nonnegative weight the `ℝ≥0∞` fibre is `ENNReal.ofReal` of the real fibre mass, once the fibre is integrable. The general-weight form of `Limit.lintegral_fibre_eq`.
- `integrable_weightedFibre_of_weightedCoeffSq_ne_top` — **every fibre, not almost every fibre.** A finite total weighted mass forces weighted `L²` integrability of the fibre at *each* lattice mode.
- `sqrt_weightedFibreSq_le` — the fibre `L²` norm is at most the total weighted norm; one summand of `weightedCoeffSq` cannot exceed the whole.

## Mathematical role

`Limit/FieldModeSum.lean` already reads the fibres of `weightedCoeffSq`, but in one direction only
(from fibrewise integrability *up* to the total mass) and at the bare Sobolev weight `⟨k,η⟩^P`
alone. Closing `MATH-R8-limitCoeffRep-pointwise-decay` needs both generalisations at once.

*A general weight*, because the Gevrey-weighted control this project actually carries is
`gevreyNormB`, i.e. `weightedCoeffSq` at `Ψ_{σ+1,λ(t),s}`, and the sup embedding
`FieldTrace.fiber_sup_le_moment_sum_on` consumes `√(∫(Ψ·‖â^{(α)}_k‖)²)` at exactly that weight.
Nothing below uses any property of the weight beyond nonnegativity and measurability, so everything
is stated for an arbitrary `MixedWeight d d`.

*The other direction*, because `RegClass.hfin`'s Gevrey conjunct is a statement about the **total**
mass, while the sup embedding wants a fibrewise `Integrable`. That implication is not a general
measure-theoretic fact — a finite total integral bounds *almost every* fibre, which is useless for a
pointwise bound at a named mode. It is true here because the lattice slot of `coeffMeasure` carries
**counting** measure, so each fibre is one term of a nonnegative `tsum` and is bounded by the whole
(`ENNReal.le_tsum`). That single observation is what makes the whole Gevrey sup embedding available.

## Downstream users

- `Limit/EpsilonLimit/PointwiseGevrey/Regularized.lean` —
  `EpsilonLimitSetup.integrable_gevreyFibre_sq` is `integrable_weightedFibre_of_weightedCoeffSq_ne_top`
  at `RegClass.hfin`'s Gevrey conjunct, and `EpsilonLimitSetup.sqrt_gevreyFibreSq_le` is
  `sqrt_weightedFibreSq_le` read against `gevreyNormB`.

## Compatibility notes

**`hfin` is not optional in the two `toReal` statements.** `(⊤ : ℝ≥0∞).toReal = 0`, so at an
infinite total mass `sqrt_weightedFibreSq_le`'s right-hand side collapses to `0` while the left-hand
side need not; the inequality would be false. The same junk-value trap as `√(∫ ·)` on a
non-integrable function, one layer up.

**Nothing here is Landau-damping-specific**, and the natural home is beside `weightedCoeffSq` in
`AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/CoeffSq.lean`. Stated here to keep the packet to
its own subtree; register entry `PROM-R8-weighted-fibre-general`.

**No `alignment:` rows.** These are measure-theoretic bookkeeping lemmas about this repo's own
carrier, not statements of `cleanLD.tex`; the page `source:` records which development they belong
to.

## Deferred tasks

None. Every declaration is unconditional given its stated hypotheses.
