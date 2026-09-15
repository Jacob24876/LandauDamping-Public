---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/BracketWeight.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.BracketWeight
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - japanese-bracket
  - sobolev
  - plancherel
  - fourier-multiplier
  - clairaut
  - coordinate-derivative
  - d1-quarantine
  - landau-damping
---

# Bracket-weight integrability and Plancherel-for-derivatives

P00A's `M007.a` and `M007.b`, the two analytic inputs to the S3 Sobolev sup-embedding, both on
`E := EuclideanSpace ℝ (Fin d)`. Thirty-seven declarations, arriving with Phase 4 Stage 5
slice 2.

## Main definitions

- `bracketWeight` — the Japanese-bracket weight `(1+‖ξ‖²)^{-q}`.
- `bracketHalfWeight` — the half-weight `(1+‖ξ‖²)^{-q/2}`, the actual `L²` function.
  **This is the part the base does not have**, and `M007.d`'s Cauchy–Schwarz split needs
  exactly it.
- `Mq` — the finiteness factor `∫ (1+‖ξ‖²)^{-q}`, **defined as the base's `C_trace`**.
- `S3RegE` — the `E`-side S3 regularity bundle: `C^{q+2}`, plus `L¹` and `L²` of every
  coordinate-iterated partial of order `≤ q`. **Deliberately weaker than Schwartz**; see below.
  The regularity clause is **finite**, and was `ContDiff ℝ ∞` until item (a) of
  `MATH-R9-limit-class-membership` (2026-09-06); `q + 2` is what the clauses below are proved
  from, and it is exactly what the `ε` limit can supply.

The coordinate-derivative calculus this module runs on — `coordDerivE`, `iteratedCoordDerivE` and
their smoothness/Clairaut/peel-one facts — moved to `FiberSobolev/CoordDerivE.lean` in the same
change; see that module's page.

## Main theorems

`M007.a`:

- `bracketWeight_nonneg`, `bracketWeight_continuous`, `bracketHalfWeight_continuous` — the
  routine facts.
- `bracketHalfWeight_sq` — the half-weight squared is the weight. **The identity the `M007.d`
  Cauchy–Schwarz split turns on.**
- `bracketWeight_integrable` — integrability for `d < 2q`. **A base citation**
  (`integrable_transverse_bracket`), not a port; only the `ℕ`-to-`ℝ` cast is local.
- `bracketHalfWeight_memLp` — the half-weight is in `L²`.
- `Mq_def` — `rfl`, identifying `C_trace` with the integral of `bracketWeight`.
- `Mq_eq_integral_normSq` — `Mq` is the squared `L²`-norm of the half-weight.
- `Mq_pos` — strict positivity for `d < 2q`. **A base citation** (`C_trace_pos`).

`M007.b`, the Fourier side (the derivative calculus itself is now
`FiberSobolev/CoordDerivE.lean`; its add-one lemma is what keeps every intermediate of the
induction below in fold form, so `S3RegE`'s coordinate-partial hypotheses suffice):

- `fourier_coordDerivE` — **the single-coordinate multiplier the induction iterates**,
  `𝓕(∂_j g) ξ = (2πi)(ξ j)·𝓕 g ξ`.
- `opNorm_le_sum_coord` — `‖L‖ ≤ ∑ᵢ ‖L eᵢ‖`. The bridge from coordinate partials to the full
  `fderiv`.
- `integrable_fderiv_iteratedCoordDerivE` — **route b1**: full-`fderiv` integrability from the
  coordinate-partial bundle alone, so `S3RegE` needs no extra clause. This is what reconciles
  Mathlib's `Real.fourier_fderiv` (which wants the full derivative integrable) with the bundle.
- `iteratedCoordDerivE_zero` — `∂^0 g = g`.
- `fourier_iteratedCoordDerivE_aux`, `fourier_iteratedCoordDerivE` — the multi-index
  multiplier, by induction on total degree.
- `norm_two_pi_I`, `norm_prod_multiplier_sq` — the modulus of the symbol. **This is where the
  deliverable's `(2π)^{2|α|}` comes from** — it is the symbol's modulus, not a normalization
  convention.
- `integral_normSq_eq_fourier` — integral-form Plancherel `∫‖f‖² = ∫‖𝓕 f‖²` on `L¹ ∩ L²`,
  bridging the `L²`-isometry statement to the integral transform.
- `integral_normSq_iteratedCoordDerivE` — **the `M007.b` deliverable**:
  `∫ ‖∂^α g‖² = (2π)^{2|α|} ∫ (ξ^α)² ‖𝓕 g‖²`.

## Mathematical role

`M007.a` supplies the `q > d/2` finiteness that makes the sup-embedding's Cauchy–Schwarz split
converge; `M007.b` converts a physical-space Sobolev norm into a Fourier-weight one. Together
they are the two halves of "`H^q` controls `L^∞` when `q > d/2`", and slice 3 assembles them.

Both are stated on `EuclideanSpace`, matching the **coordinate** iterated partial rather than
the symmetric `iteratedFDeriv` — which is what makes them composable with
`CoordSobolev.iteratedCoordDerivX` under the `M007.g` bridge, since the two use the same fold.

## `M007.a` is half base-covered, and the covered half is the analysis

`AnalysisBase.CylinderFourier.C_trace m mm = ∫ (1+‖y‖²)^{-mm}` **is** the source's `Mq`, and
the base carries both facts P00A needs about it: `integrable_transverse_bracket` (the
`integrable_rpow_neg_one_add_norm_sq` reuse at `r = 2q`, using
`finrank ℝ (EuclideanSpace ℝ (Fin d)) = d`) and `C_trace_pos`. So `Mq` is *defined* as
`C_trace` and both facts are citations.

**This is the second ingredient the Stage-5 blueprint's finding (d) missed** (after
`mixedCoeffSquare`/`parseval_mixed` on the `Plancherel` page). The pattern is now clear enough
to state as a rule: the blueprint checked the *deliverable* names, and coverage lives in the
*ingredients*.

**What is not covered is the half-weight.** `bracketHalfWeight`, `bracketHalfWeight_sq`,
`bracketHalfWeight_memLp` and `Mq_eq_integral_normSq` have no base analogue, and `M007.d` needs
all four: it splits `(1+‖ξ‖²)^{-q} = (half-weight)²` and applies Cauchy–Schwarz to the halves.
So the milestone is genuinely part-citation, part-migration.

## `M007.b` is not covered, and the near-miss is worth recording

`AnalysisBase`'s `SourceNormalized/EtaDeriv.lean` has
`integral_norm_sq_etaDerivWord_srcFtCLM`, which *is* a Plancherel-for-derivatives identity.
**It is not this one**, on three counts:

1. indexed by derivative **words** `Fin N → Fin n`, not multi-indices;
2. stated for **Schwartz** functions, not the weaker S3 bundle;
3. using the **source-normalized** transform `srcFtCLM`, not Mathlib's `𝓕`.

Point 2 is decisive. Re-expressing `M007.b` against it would mean strengthening the hypothesis
on the `M008` fibre from "smooth with `L¹ ∩ L²` coordinate partials" to "Schwartz", and the
fibre — a Schwartz Gaussian convolved with an `L¹` function — **is not Schwartz.** So this is a
genuine 25-declaration port, and the reason is recorded rather than left as unexplained
duplication.

Two dependencies *are* base-covered and are cited:
`AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral`
and Mathlib's `Lp.norm_fourier_eq`.

## Downstream users

None yet. Slice 3 (`SupEmbedding`) consumes essentially all of it; `iteratedCoordDerivE` and
`S3RegE` run through the rest of `FiberSobolev`, and `continuous_of_S3RegE` — the `D-2`
ingredient — is stated on `S3RegE` in slice 6.

## Compatibility notes

- Imports `Mathlib`, `AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2`,
  `AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.LineTrace.Marginal` (for `C_trace`)
  and the slice-2 `Plancherel` module.
- **Importing `LineTrace.Marginal` is not a reversal of the `SobolevLineTraceByDensity`
  deferral.** That deferral is about the *TestProject* module of that name, which is not
  ported; `C_trace` is a declaration in `AnalysisBase`, and importing base modules is always
  available.
- **No re-typing was required.** The source states all of `M007.a`/`M007.b` on
  `EuclideanSpace ℝ (Fin d)` already, so the `X d`/`EuclideanSpace` seam that the Stage-5
  blueprint flags as the block's crux **does not arise in this module**. It arrives at `M007.g`,
  in slice 3.
- **`coordDerivE` uses `EuclideanSpace.single j 1`, where `CoordSobolev.coordDerivX` uses
  `Geometry.coordinateDirection j`.** Deliberate: the two spaces carry different norms, and the
  bridge between the derivatives is `M007.g`'s job, not a coercion's.
- **`Mq_eq_integral_normSq` needed a `change` step** the source did not: `integral_congr_ae`
  leaves a beta-unreduced goal here, and `rw` will not see through it. This is the fourth
  instance in Phase 4 of that pattern; `change`, not `show`, per the project's linter.
- **No `alignment:` rows.** `M007.a` and `M007.b` are milestone *steps*: P00A's labels in this
  region are `eq:P00A-fiber-Wq2` (slice 6) and `prop:P00A-field-WNinf-x` (slice 8), and neither
  the bracket weight nor the Plancherel-for-derivatives identity carries a label of its own.
  Verified by enumerating `\label{` in the packet, not by reading citations. `M0NN.x` milestone
  tags are never `label:` values.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 208–689 at
  TestProject tag `phase4-reference` (`d806e17`), except that `bracketWeight_integrable` and
  `Mq_pos` are now base citations and `Mq` is defined as `C_trace`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **A promotion question is open and deliberately not decided here.** `coordDerivE`,
  `iteratedCoordDerivE`, `S3RegE` and `integral_normSq_iteratedCoordDerivE` mention no
  Landau-damping object, so by D1's test they are promotion candidates in the same way
  `Base/CoordSobolev.lean` is — they are its `EuclideanSpace`-side mirror. They are **not** split
  out, because the staging plan §5 names a *different* cut for `FiberSobolev`'s promotable
  content ("the Sobolev sup-embedding and Gaussian-kernel convolution-smoothness lemmas") and
  fixing a per-module boundary mid-stage would fragment it. **Revisit at the Stage-5 close**,
  when all of `FiberSobolev` is visible.
