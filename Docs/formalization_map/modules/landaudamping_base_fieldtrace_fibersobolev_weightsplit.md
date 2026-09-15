---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/WeightSplit.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.WeightSplit
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - japanese-bracket
  - sobolev
  - cauchy-schwarz
  - holder
  - fourier-multiplier
  - d1-quarantine
  - landau-damping
---

# The Japanese-bracket aggregate and the Cauchy–Schwarz `L¹` control

P00A's `M007.c` and `M007.d`, the middle two steps of the S3 sup-embedding, on
`E := EuclideanSpace ℝ (Fin d)`. Sixteen declarations, arriving with Phase 4 Stage 5 slice 3.

Together they convert **"the derivatives are `L²`" into "the transform is `L¹`"**, which is what
`M007.e`'s Fourier inversion needs.

## Main definitions

- `bracketAggConst` — the aggregation constant `C_{d,q} := (d+1)^q`. Named and opaque-positive;
  consumers read only `bracketAggConst_pos`.
- `weightedFourier` — the weighted transform `(1+‖ξ‖²)^{q/2} ‖𝓖 ξ‖`, the `L²` **second** factor
  of the Cauchy–Schwarz split.

## Main theorems

- `bracketAggConst_pos` — positivity.
- `one_add_sum_pow_le_sum_monomials` — **the combinatorial core.**
  `(1 + ∑ⱼ yⱼ)^q ≤ (d+1)^q ∑_{|α|≤q} ∏ⱼ yⱼ^{α j}` for nonnegative `y`. The power-mean bound
  `pow_sum_le_card_mul_sum_pow` plus the observation that `1` and each `y_k^q` are *single*
  summands of the monomial sum — the `α = 0` and `α = q·e_k` terms.
- `one_add_normSq_pow_le` — **`M007.c` pointwise**:
  `(1+‖ξ‖²)^q ≤ (d+1)^q ∑_{|α|≤q} (2π)^{2|α|} (ξ^α)²`. The `(2π)^{2|α|} ≥ 1` factors (using
  `π > 3`) only enlarge the right side, which is why the constant stays free of `2π`.
- `integrable_normSq_fourier` — `𝓕 f ∈ L²` for `f ∈ L¹ ∩ L²`, giving integrability of `‖𝓕 f‖²`.
- `weighted_integral_normSq_le` — **the `M007.c` deliverable**:
  `∫ (1+‖ξ‖²)^q ‖𝓖‖² ≤ C_{d,q} ∑_{|α|≤q} ∫ ‖∂^α g‖²`. `integral_mono_of_nonneg` against the
  integrable dominant, then `M007.b` converts each monomial integral to a derivative integral.
- `bracketHalfWeight_nonneg` — nonnegativity of the first split factor.
- `memLp_fourier` — `𝓕 g ∈ L²` for `g` in the S3 bundle. **Only the `α = 0` clause is used**: it
  says `g` itself is `L¹ ∩ L²`.
- `integrable_weighted_normSq_fourier` — integrability of the `M007.c` integrand. **This re-runs
  the `M007.c` domination rather than following from `weighted_integral_normSq_le`**: that bounds
  the integral, whereas here integrability itself is wanted.
- `weightedFourier_nonneg` — nonnegativity.
- `bracketHalfWeight_mul_weightedFourier` — **the split telescopes**:
  `(1+‖ξ‖²)^{-q/2} · weightedFourier = ‖𝓖 ξ‖`. The exponents cancel; this is the entire content
  of "weight split".
- `weightedFourier_sq` — its square is the `M007.c` integrand, which is what routes the second
  Cauchy–Schwarz factor into `M007.c`.
- `memLp_weightedFourier` — the second factor is `L²`.
- `integrable_fourier` — **`M007.d` integrability**: `𝓖 := 𝓕 g ∈ L¹`, as a product of two `L²`
  functions.
- `fourier_L1_bound` — **the `M007.d` deliverable**:
  `∫ ‖𝓖‖ ≤ √Mq · √(C_{d,q} ∑_{|α|≤q} ∫ ‖∂^α g‖²)`.

## Mathematical role

This is the quantitative heart of "`H^q` controls `L^∞` when `q > d/2`". `M007.c` says the
Japanese-bracket weight is controlled by the derivative monomials; `M007.d` spends that control
through Hölder to put `𝓖` in `L¹`, which is exactly the hypothesis Fourier inversion needs.

**`d < 2q` enters the chain here for the first time**, and not cosmetically: it appears via
`bracketHalfWeight_memLp`, i.e. as the condition making `∫ (1+‖ξ‖²)^{-q}` finite. That *is* the
Sobolev threshold `q > d/2`, and the whole embedding fails without it.

## A deviation from the blueprint's seam table

The Stage-5 blueprint put `M007.c`–`M007.g` in a **single** 674-line module,
`FiberSobolev/SupEmbedding.lean`, and slice 3 was to be that one module. **Split in two on the
`M007.d`/`M007.e` boundary**: this module is `M007.c`+`M007.d`; `SupEmbedding.lean` is
`M007.e`–`M007.g`.

The reason is measurement, not design: the blueprint's 674 was source lines, and at this
project's docstring density a single module would land near 1,000 and trip the 800-line soft cap
that §3 of the blueprint promised every module would respect. The cut is still contiguous on the
source's own milestone boundaries, so the bisection property §3 was protecting is preserved.

## Downstream users

`FiberSobolev/SupEmbedding.lean` (slice 3), which consumes `fourier_L1_bound`,
`integrable_fourier` and the constants. Nothing outside the `M007` chain reads this module.

## Compatibility notes

- Imports `Mathlib`, `LandauDamping.Base.MultiIndex` and the slice-2 `BracketWeight` module.
- **`multiIndexLeDeg` is `MultiIndex.multiIndexLeDeg`** from Stage 4, so the module `open`s
  `MultiIndex` — the one-line cost of Stage 4's namespace call, as predicted there.
- **Two `show` steps became `change`.** `integral_congr_ae` and `Integrable.congr` leave
  beta-unreduced goals, which `rw` will not see through; `change` rather than `show` per this
  project's linter. The fifth and sixth instances of this pattern in Phase 4.
- **No `alignment:` rows.** `M007.c` and `M007.d` are milestone steps with no P00A label. The
  Sobolev embedding they build toward is invoked *inside the proofs* of
  `lem:P00A-continuous-fibers` and `cor:P00A-density-trace-bound` — both slice 6 — and is never
  stated as a labelled result. Established by reading the packet's proofs, not by matching
  citations; `M0NN.x` milestone tags are never `label:` values.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 690–1071 at
  TestProject tag `phase4-reference` (`d806e17`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The `FiberSobolev` promotion question is still open**, as recorded on the `BracketWeight`
  page: this module's content is also LD-agnostic. Revisit at the Stage-5 close, when the whole
  of `FiberSobolev` is visible, rather than fixing a boundary per module.
