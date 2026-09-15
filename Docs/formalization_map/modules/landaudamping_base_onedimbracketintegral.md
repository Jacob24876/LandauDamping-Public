---
module_path: LandauDamping/Base/OneDimBracketIntegral.lean
import_path: LandauDamping.Base.OneDimBracketIntegral
namespace: OneDimIntegralEstimates
dependency_layer: FunctionSpaces
status: production
source: infra-integral-estimates-b
alignment:
  - label: lem:scaled
    declaration: integral_mixedBracket_onLine_rpow_eq
    status: partial
    divergence: >
      The enclosing lemma of `eq:scaled-t`, added at Stage 8 slice 2 by the
      enclosing-label test. `partial` because the lemma states the scaled bracket
      integral for `p > 1/2` and general `k ≠ 0` together with the constant's
      finiteness; the Lean proves the identity `eq:scaled-t` at the exponents the
      Volterra adapter consumes, and does not restate the constant's finiteness
      separately.
  - label: eq:scaled-t
    declaration: integral_mixedBracket_onLine_rpow_eq
    status: proved
tags:
  - one-dim-integral
  - mixed-bracket
  - frequency-line
  - rpow
  - change-of-variables
  - promotion-candidate
---

# The on-line bracket integral `∫₀^∞ ⟨k, kt⟩^(-2p) dt`

A single-declaration adapter: the closed evaluation of the on-line mixed-bracket
power integral,

`∫_{t>0} ⟨k, kt⟩^(-2p) dt = |k|⁻¹ · ⟨k⟩^(1-2p) · ∫_{w>0} (1+w²)^(-p) dw`
(`1/2 < p`, `k ≠ 0`),

where `⟨k, kt⟩ = CylinderFourier.mixedBracket k (t • latticeToEuclidean k)`,
`|k| = CylinderFourier.latticeNorm k` and `⟨k⟩ = CylinderFourier.latticeBracket k`.

## Main theorems

- `integral_mixedBracket_onLine_rpow_eq` — **the on-line bracket integral.** For
  `1/2 < p` and a nonzero lattice frequency `k`, the `(0,∞)` integral of
  `⟨k, kt⟩^(-2p)` evaluates in closed form as
  `|k|⁻¹ · ⟨k⟩^(1-2p) · ∫_{w>0} (1+w²)^(-p) dw`. Exact identity, no
  integrability hypothesis: `⟨k, kt⟩^(-2p) = (⟨k, kt⟩²)^(-p)` (rpow, base `≥ 0`),
  `CylinderFourier.mixedBracket_onLine_sq` turns the base into
  `1 + (1+t²)·|k|²`, which is
  `OneDimIntegralEstimates.integral_one_add_one_add_sq_mul_sq_rpow_eq`'s integrand at
  `m = |k| > 0` (`CylinderFourier.one_le_latticeNorm`), and
  `⟨k⟩^(1-2p) = (1+|k|²)^((1-2p)/2)` via `latticeBracket_eq_sqrt` and
  `Real.sqrt_eq_rpow`.

## Mathematical role

This is the `Real.rpow` weight integral that the `L²_t → L¹_t` conversion of
`volterra-density-decay-a` runs on: squaring the paper's `eq:L2-L1-mode` constants
`c_{σ,α}·|k|^{-1/2}·⟨k⟩^{1/2-(σ+α)}` reproduces exactly this identity's right-hand
side at `p = σ+α`, so the Cauchy–Schwarz step downstream can quote a closed value
rather than re-deriving a change of variables. `AnalysisBase`'s
`FunctionSpaces/OneDimIntegralEstimates.lean` deliberately stopped short of the
composed corollary (its module docstring says a downstream consumer "can compose
`integral_one_add_one_add_sq_mul_sq_rpow_eq` with that change of variables
directly; nothing is lost by not restating the composed corollary in advance of a
concrete use"). This module is that concrete use.

## Why this lives under `Base/`

Nothing here mentions a Landau-damping object — no parameters, no echo kernel, no
Vlasov–Poisson field, no Volterra kernel. It is a generic one-dimensional integral
identity for the cylinder frequency-line bracket and therefore a **promotion
candidate for `AnalysisBase.FunctionSpaces.OneDimIntegralEstimates`** under Phase 4
decision D1 (quarantine locally, promote in batches). The namespace deliberately
mirrors that base module (`OneDimIntegralEstimates`), so promotion is a file append
with zero renaming. Do not add anything Landau-damping-specific here; that would
forfeit the promotion.

## Downstream users

`LandauDamping/Volterra/DensityDecayTransfer/` imports it at the head of the chain
(via `Basic.lean`); its consumer is the `L²_t → L¹_t` transfer slice
(`DecayTransfer`, Stage 3 slice 3).

## Compatibility notes

- Imports `Mathlib`, `AnalysisBase.Geometry.PeriodicBox` (for the `LatticeVec`
  abbreviation, byte-identical on both sides),
  `AnalysisBase.FunctionSpaces.OneDimIntegralEstimates` and
  `AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine`.
- **Velocity-frequency re-typing.** The velocity-frequency slot is
  `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's
  sup-normed `PDEGeometry.X d = Fin d → ℝ`, so the source's `latticeVecToX k` is
  `CylinderFourier.latticeToEuclidean k`. This is a *silent* change if missed —
  the sup norm compiles and computes a different real number — and it is what makes
  the `⟨k, kt⟩² = 1 + (1+t²)|k|²` identity true here.
- **Two spelling normalizations, no change of real number.** `latticeFreqSq k` is
  `latticeNorm k ^ 2` (`CylinderFourier.latticeNorm_sq`), hence the source's
  `Real.sqrt (latticeFreqSq k)` is `latticeNorm k`; this removes the source's
  `hm2 : m ^ 2 = latticeFreqSq k` side condition outright. `japaneseBracket k` is
  `CylinderFourier.latticeBracket k`, whose `√(1 + |k|²)` display is
  `latticeBracket_eq_sqrt` (replacing the source's `japaneseBracket_def`).
- **`eq:scaled-t` resolves, and the row is claimed.** The formalizer correctly
  declined to guess this label: it is in none of the four registered Volterra
  papers. Resolving it turned up a provenance defect rather than a bad citation —
  it is `infra/infra_integral_estimates_B.tex:152` (inside `lem:scaled`), whose
  statement `|k|⁻¹·⟨k⟩^{1-2p}·c_{2p}²` is *exactly* this declaration's, and that
  file was **untracked**: TestProject `07684c7` scoped the tex un-ignore to the
  repo root and `IntakeTex/`, so every citation into `infra/` resolved nowhere.
  Fixed in TestProject `69b5963` (tag **`phase4-tex-sources-2`**, 11 files across
  `infra/` and `inputs/`); the slug `infra-integral-estimates-b` is now registered
  and this page's `source:` points at the paper the declaration is actually from.
  Same defect as the original missing-tex one, one directory over, and found the
  same way — by trying to resolve the citation instead of reading it.
- **Verbatim port** of `PDE/HarmonicAnalysis/OneDimIntegralEstimates.lean:491–522`
  (section `BracketCorollaries`) at TestProject tag `phase4-volterra-split`
  (`adf5841`): the statement is verbatim modulo the re-typing and the two spellings
  above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- Promotion to `AnalysisBase.FunctionSpaces.OneDimIntegralEstimates` under D1 is
  pending a batch; the file is a plain append there (same namespace, same
  dependencies, all of which are already base modules).
