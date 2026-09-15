---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/SupEmbedding.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.SupEmbedding
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - sobolev-embedding
  - fourier-inversion
  - coordinate-derivative
  - measure-preserving
  - euclidean-bridge
  - d1-quarantine
  - landau-damping
---

# The S3 Sobolev sup-embedding

P00A's `M007.e`, `M007.f` and `M007.g` — the end of the `M007` chain and its deliverable.
Twenty-two declarations, arriving with Phase 4 Stage 5 slice 3.

    ∀ η, ‖g η‖ ≤ CqCore d q · etaSobolevNorm q g,      integer q > d/2,

on the packet surface `X d`. **This module carries the `X d`/`EuclideanSpace` seam that the
Stage-5 blueprint flags as the crux of the whole block.**

## Main definitions

- `CqCore` — the embedding constant `C_q := √(Mq · C_{d,q})`. Named and opaque-positive.
- `xToEuclidean`, `euclideanToX` — the re-norming maps between `X n` and
  `EuclideanSpace ℝ (Fin n)`, thin wrappers over `WithLp.toLp 2` / `WithLp.ofLp`.
- `piLpCLE` — the continuous linear equivalence `E ≃L[ℝ] (Fin d → ℝ)`. **The object the chain
  rule goes through**, and the reason the seam is a chain rule rather than a coercion.
- `S3RegX` — the `X d` regularity bundle, mirror of `S3RegE`: `C^{q+2}` plus `L¹`/`L²` of every
  coordinate-iterated partial of order `≤ q`. **The regularity clause is finite**, and read
  `ContDiff ℝ ∞` until item (a) of `MATH-R9-limit-class-membership` (2026-09-06): that was
  strictly stronger than anything any consumer used, and it made the bundle *structurally*
  unsatisfiable at the `ε` limit, whose zeroth fibre's `η`-derivatives are the retained velocity
  moments and so is only finitely differentiable. The differentiation range is `q`, as the two
  `L^p` clauses say; the `+2` is Mathlib's Clairaut budget for the fold identity the Fourier chain
  runs on (`FieldTrace.coordDerivE_iteratedCoordDerivE_of_le`, read at `|β| + 1 ≤ q`), documented
  in `FiberSobolev/CoordDerivE.lean`. A regularized (`ε > 0`) producer discharges it from `C^∞` by
  `CoordSobolev.contDiff_nat_of_infty`. **The packet-facing predicate**:
  `M008`/`M009` discharge this, never `S3RegE`.

## Main theorems

`M007.e`:

- `continuous_of_S3RegE` — `g` in the S3 bundle is continuous. Recorded separately because
  `D-2`'s `densityTrace_wellDefined` consumes exactly this in slice 6.
- `fourierInv_fourier_eq_of_S3RegE` — `𝓕⁻(𝓕 g) = g`. Mathlib's inversion needs
  `Integrable (𝓕 g)`, and supplying that **is** what `M007.a`–`M007.d` were for.
- `norm_le_L1_fourier` — **the `M007.e` deliverable**: `∀ ξ, ‖g ξ‖ ≤ ∫ ‖𝓕 g‖`. The character is
  unimodular, so `norm_integral_le_integral_norm` loses nothing. **This is the step that turns an
  integral bound into a pointwise one.**

`M007.f`:

- `CqCore_pos` — `0 < C_q` for `d < 2q`.
- `norm_le_CqCore_sobolev` — the core embedding on `E`. Purely algebraic assembly of `M007.e`
  and `M007.d`, the constant splitting by `Real.sqrt_mul`.

`M007.g`, the bridge:

- `euclideanToX_xToEuclidean`, `xToEuclidean_euclideanToX` — the round trips.
- `xToEuclidean_measurePreserving` — **the measure-theoretic half of the bridge, and it is
  free.** Both spaces carry the Lebesgue measure of `Fin n → ℝ`, so this is Mathlib's
  `PiLp.volume_preserving_toLp`. It is why every `∫ ‖·‖²` transfers with **no constant**.
- `coordDerivX_pullback` — **`M007.g` Lemma A, the single delicate step of the whole seam.**
  `∂_{x_j}(hE ∘ xToEuclidean) = (∂_{ξ_j} hE) ∘ xToEuclidean`, by the chain rule through
  `piLpCLE`. The key computation is
  `(piLpCLE d).symm (Pi.single j 1) = EuclideanSpace.single j 1`, true by `rfl` because the two
  "single" vectors *are* the same element of `Fin d → ℝ`.
- `iterate_coordDerivX_pullback` — Lemma B, Lemma A through an iterate.
- `foldr_coordDerivX_pullback` — Lemma C, through the `foldr`. **Available only because the two
  multi-index derivatives were defined with the same fold.**
- `iteratedCoordDerivX_eq_E` — the reconciliation `∂_x^α g = (∂_ξ^α gₑ) ∘ xToEuclidean`. **The
  last place in the block where the `X d`/`E` distinction is visible.**
- `integral_normSq_iteratedCoordDerivX_eq_E` — the integral transfer.
- `etaSobolevNormSq_eq_E` — `CoordSobolev.etaSobolevNormSq q g` *is* the `E`-side radicand.
- `S3RegE_of_S3RegX` — bundle transfer, via the reconciliation in both the `Integrable` and
  `MemLp` clauses — which is why Lemma A had to come first.
- `sobolev_sup_embedding_continuous` — continuity on `X d`.
- `sobolev_sup_embedding` — **THE `M007` DELIVERABLE**, and one of the four external deliverables
  the Stage-5 gates name.

## Mathematical role

`W^{q,2}(ℝ^d) ↪ C⁰_b(ℝ^d)` for `q > d/2`, on the packet's surface.

**Pointwise, not an `sSup`** — deliberately, so `M009` can evaluate it at the single point
`η = k·t`, which is exactly what `densityTrace` is. That requirement is the reason `M007.e` goes
through Fourier inversion rather than through an `L^∞`-norm estimate: inversion gives a value at
*every* point, an `L^∞` bound only gives one a.e.

## The seam, and what was actually delicate

The Stage-5 blueprint named this as the block's top risk: "the block is internally mixed between
`X d` and `EuclideanSpace` … expect the `M007.g` bridge to be the crux, and check it first when
something does not typecheck."

**The assessment was right about the location and generous about the size.** Two of the three
things a re-typing seam usually costs turned out free here:

1. **Measure**: nothing to do. Both spaces carry the same underlying Lebesgue measure, so
   `PiLp.volume_preserving_toLp` transfers every integral with no constant.
2. **Elements**: nothing to do. The map is the identity on `Fin d → ℝ`; only the norm differs.
3. **Derivatives**: this is the real content. `coordDerivX` differentiates along `Pi.single j 1`
   in the sup-normed space, `coordDerivE` along `EuclideanSpace.single j 1` in the Euclidean one.
   Same vector, different ambient norms, so the identity needs a chain rule through `piLpCLE` —
   **not** a coercion.

And (3) is about **40 lines**: `coordDerivX_pullback` plus two inductions. It is short because
`CoordSobolev.iteratedCoordDerivX` and `iteratedCoordDerivE` were defined with the *same* `foldr`
over `List.finRange d`, which makes Lemma C a one-line induction instead of a commutation
argument. Both modules record that agreement deliberately; this is where it pays.

The build was green first try, including the seam.

## `EuclideanFourierBridge` collapses to three declarations

The source routes `M007.g` through `PDE/HarmonicAnalysis/EuclideanFourierBridge.lean`, 220 lines.
**Measured against this block it reduces to three declarations used in exactly one milestone**:
`xToEuclidean`, `euclideanToX` and `xToEuclidean_measurePreserving` are referenced 29, 19 and a
handful of times inside `M007.g` and **zero times anywhere else in `FieldTrace`** — not in the
rest of `FiberSobolev`, not in `FieldBound`, not in `PullbackField`. The remaining ~200 lines
(`sourceVelocityFourierEuclidean`, `euclideanFourierL2`, the Schwartz-square lemmas) are
unreferenced.

All three are thin Mathlib wrappers, so they are **declared locally rather than by porting the
module.** This is the third instance of the staging plan's `PhaseMixing` pattern ("2,790 ln
reduces to two lemmas"), after `PhaseMixing` itself and the Fourier synthesis of slice 1. The
rule generalizes: **measure a support module's footprint against the consumer before porting it.**

## Downstream users

None yet. `sobolev_sup_embedding`, `S3RegX` and `continuous_of_S3RegE` are consumed by slices 4–6
(`M008`/`M009`), where `S3RegX` is discharged for the Gaussian-convolution fibre and the
embedding is evaluated at `η = k·t` to give `densityTrace_bound`.

## Compatibility notes

- Imports `Mathlib`, `LandauDamping.Base.CoordSobolev` (slice 1) and the slice-3 `WeightSplit`
  module.
- **Split from `WeightSplit.lean` on the `M007.d`/`M007.e` boundary**, a deviation from the
  blueprint's single-module seam table; see that page for the reason and why the bisection
  property survives.
- **The three bridge declarations are new here, not ported.** They are `WithLp.toLp 2`,
  `WithLp.ofLp` and `PiLp.volume_preserving_toLp` under the source's names, kept so that any
  later slice reading the source finds the same vocabulary.
- **One `show` became `change`** in `coordDerivX_pullback`, per this project's linter.
- **No `alignment:` rows.** The Sobolev embedding is invoked *inside the proofs* of
  `lem:P00A-continuous-fibers` and `cor:P00A-density-trace-bound` — both slice 6 — and P00A never
  states it as a labelled result. Established by reading the packet's proof text. The labels this
  module serves will carry rows on the slice-6 page, against the declarations that state them.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1072–1363, with
  the bridge from `PDE/HarmonicAnalysis/EuclideanFourierBridge.lean` lines 33–54, at TestProject
  tag `phase4-reference` (`d806e17`).

## Compatibility notes — the 2026-09-06 finitization

- `S3RegX`'s and `S3RegE`'s first conjunct changed from `ContDiff ℝ ∞` to `ContDiff ℝ (q+2)`.
  Consumers were unaffected (none used more than `q + 2` orders); producers add one token,
  `CoordSobolev.contDiff_nat_of_infty h (q + 2)`.
- `iteratedCoordDerivX_eq_E`, `integral_normSq_iteratedCoordDerivX_eq_E` and
  `etaSobolevNormSq_eq_E` were **generalized in place** to a finite order with a `ℕ` side
  condition, rather than duplicated: the `X`-to-`E` pullback uses no Clairaut, so its budget is
  exactly the `|α|` derivatives the identity mentions. Their one external caller
  (`Limit/EquilibriumBridge/SchwartzMoments.lean`) was re-pointed in the same change.
- `iterate_coordDerivX_pullback` and `foldr_coordDerivX_pullback` likewise.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **The `FiberSobolev` promotion question remains open** (see the `BracketWeight` page).
  `sobolev_sup_embedding` is named explicitly in the staging plan §5 as a promotion candidate, so
  this module is the one where that cut will actually bite; the bridge declarations would go with
  it. Decide at the Stage-5 close.
