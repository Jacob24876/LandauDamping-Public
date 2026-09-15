---
module_path: LandauDamping/Base/SchurTestENN.lean
import_path: LandauDamping.Base.SchurTestENN
namespace: SchurTest
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
tags:
  - schur-test
  - mixed-l2
  - kernel-operator
  - ennreal
  - lintegral
  - counting-measure
  - monotone-convergence
  - promotion-candidate
---

# The Schur test on `L²_t ℓ²_k`, restated on `ℝ≥0∞`, and its `k`-diagonal specialization

## Main definitions
- `TKbarE` — the majorant operator `TKbar` at an **`ℝ≥0∞`-valued** density: `TKbarE K G (t,k) =
  ∑'_ℓ ∫⁻_{[0,∞)} K(t,τ,k,ℓ)·G(τ,ℓ) dτ`. Unlike `TKbar`, the density may be `⊤`.
- `truncE` — `G` truncated at height `n`, so that `ENNReal.toReal` is faithful on it.
- `cRep` — the `ℂ`-valued representative `p ↦ ((G p).toReal : ℂ)` of a finite `ℝ≥0∞` density.
- `diagKernel` — the `k`-diagonal lift `K t τ k ℓ = if k = ℓ then N t τ else 0` of a scalar time
  kernel.

## Main theorems
- `TKbarE_mono` — monotonicity of `TKbarE` in the density.
- `truncE_ne_top`, `truncE_le`, `monotone_truncE` — the truncation is finite, below `G`, increasing.
- `iSup_min_natCast`, `iSup_truncE` — `⨆_n min x n = x` in `ℝ≥0∞`, so the truncations increase to `G`.
- `enorm_cRep`, `measurable_cRep`, `measurable_truncE` — the representative's norm is the density
  again, and both constructions preserve measurability.
- `TKbar_cRep_eq` — on a finite density, the `ℂ`-valued majorant at the representative **is** the
  `ℝ≥0∞`-valued one.
- `measurable_TKbarE`, `measurable_kernelE_mul` — measurability of the operator, and of one `ℓ`-fiber
  of its integrand.
- `lintegral_TKbarE_sq_le` — **the `ℝ≥0∞` Schur core**: `∫⁻ (TKbarE K G)² dν ≤ ofReal(A·B)·∫⁻ G² dν`.
- `diagKernel_nonneg`, `diagKernel_eq_zero`, `diagKernel_self` — the diagonal kernel's three values.
- `measurable_diagKernel` — its joint measurability, over the measurable diagonal of `Lat d × Lat d`.
- `TKbarE_diagKernel`, `rowSum_diagKernel`, `colSum_diagKernel` — at the diagonal kernel the operator
  is the scalar time convolution mode by mode, and the row/column sums collapse to the two scalar
  time integrals of `N`.
- `lintegral_diagKernel_sq_le` — **the `k`-diagonal Schur test on `ℝ≥0∞`**, the consumer surface.
- `measurable_diagOp` — measurability of that operator, in the shape the consumer integrates.

## Mathematical role
`SchurTest.schur_test_l2` and its `ℝ≥0∞` core `SchurTest.lintegral_tsum_TKbar_sq_le` are stated at a
**`ℂ`-valued** density `h`, which enters only through `‖h(τ,ℓ)‖₊` — a *finite* nonnegative number. A
consumer whose density is `ℝ≥0∞`-valued and **total** (an `⨆` or a `∑'` allowed to be `⊤`) therefore
cannot instantiate it. This module crosses that carrier seam once, by truncating the density at
height `n`, quoting the `ℂ`-valued core at the truncation's real representative, and passing to the
monotone limit — `∫⁻`, `∑'` and squaring all commute with a monotone supremum.

The `k`-diagonal specialization is what P11 item 23 consumes twice: with a diagonal kernel the mode
is a spectator, `rowSum`/`colSum` collapse to `∫⁻_τ N(t,τ)` and `∫⁻_t N(t,τ)`, and `√(A·B)` is the
scalar Schur constant. **It is not a hand-rolled scalar Schur test** — it is `schur_test_l2`'s own
core, instantiated.

## Compatibility notes

**This is the same carrier seam `Base/DiscreteYoungENN.lean` crosses**, for the same measured reason
and in the same shape: an `ℝ`-valued, hypothesis-gated original beside an `ℝ≥0∞`-valued,
hypothesis-free restatement, with the consumers taking the latter. P11 has now hit this mismatch
three times (items 11b, 20, 23).

**The `Classical` opening is deliberately absent from `diagKernel`.** `Lat d` has decidable equality
(`Fin d → ℤ` is a `Fintype`-indexed product of decidable types), so the `if` needs no classical
instance. A `Classical.propDecidable` baked into the *definition* would have to be matched by every
`if_pos`/`if_neg` downstream, which is the mechanical trap recorded for item 22's `(1 − 1_HL)`.

**No dependency on `LandauDamping.Base.DiscreteYoungENN`.** That file's `sq_iSup_le_iSup_sq` is
exactly the six-line `ENNReal.iSup_mul`/`ENNReal.mul_iSup` argument the monotone limit needs, but
importing it would drag a `LandauDamping`-namespace file (and, transitively,
`Base/GevreySymbol/MomentSum.lean`) under a module that is otherwise Landau-damping-free. The
argument is inlined in the one proof that uses it instead, so that the promotion of this file does
not have to unpick a dependency.

## Downstream users
`LandauDamping/Gevrey/Density/EasyBound.lean` — `thm:P11-easy`, twice (at `N₁` and at `Ñ₂`).

## Deferred tasks
Nothing here mentions a Landau-damping object, so this module is a **promotion candidate for
`AnalysisBase`**, staged beside its parent `Base/SchurTest.lean` under Phase-4 decision D1
(quarantine locally, promote in batches). See `_formalization/analysisbase_promotion_ledger.md`.
On promotion the two files travel together, and the inlined sup-square argument merges with
`DiscreteYoungENN`'s `sq_iSup_le_iSup_sq`.
