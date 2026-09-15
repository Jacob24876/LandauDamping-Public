---
module_path: LandauDamping/Base/FieldTrace/FiberSobolev/ConvSmoothness.lean
import_path: LandauDamping.Base.FieldTrace.FiberSobolev.ConvSmoothness
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
tags:
  - field-trace
  - convolution
  - smoothness
  - differentiation-under-integral
  - coordinate-derivative
  - translation-invariance
  - d1-quarantine
  - landau-damping
---

# Convolution smoothness and the derivative-on-kernel identity

P00A's `M008.d`, chunks B and `P3` plus the milestone deliverables. Twenty-nine declarations,
arriving with Phase 4 Stage 5 slice 5.

The payload is

    ∂^α (ϑ̂_ε ∗ S)  =  (∂^α ϑ̂_ε) ∗ S,

**and that identity is what makes the rest of `M008` possible**: it converts a derivative of an
object about which nothing is known (`J_ε`, which involves the data `a`) into a derivative of one
about which everything is known (the Gaussian), leaving the data untouched under the integral.

## Main definitions

- `convKernel` — the convolution `η ↦ ∫ ξ, S ξ • H (η − ξ)`, with general `ℂ`-scalar codomain.

## Main theorems

Chunk B (`P2`), general infrastructure:

- `convKernel_apply` — the `rfl` display.
- `KernelBounded.bddSelf`, `KernelBounded.bddFDeriv`, `KernelBounded.fderivBdd` — the order-`0`
  and order-`1` specializations of the uniform bound, in the shapes the next lemma wants.
- `hasFDerivAt_convKernel` — **the heart of the milestone.** Differentiation under the integral
  (`hasFDerivAt_integral_of_dominated_of_fderiv_le`) with **dominator `M·‖S‖`**, where `M` is
  chunk A's uniform kernel bound. This is precisely where `KernelBounded` substitutes for
  compact support.
- `differentiable_convKernel`, `fderiv_convKernel` — the derivative falls on the kernel.
- `contDiff_convKernel_aux` — the `C^n` induction, **generalised over the codomain**: one
  differentiation replaces `G` by `X N →L[ℝ] G`, so without that generalisation the induction
  hypothesis would not apply to the derivative.
- `contDiff_convKernel` — `C^∞` for a `KernelBounded` kernel and integrable `S`.
- `integrable_smul_kernel` — integrability of the integrand.
- `KernelBounded.clm_comp` — `KernelBounded` survives post-composition with a continuous linear
  map, which is what keeps the codomain-generalised induction inside the hypothesis class.

Coordinate-derivative smoothness and `KernelBounded` closure:

- `contDiff_coordDerivX`, `contDiff_iterate_coordDerivX`, `contDiff_foldDerivX` — the `X N`
  mirrors of the `BracketWeight` smoothness chain.
- `KernelBounded.coordDerivBdd`, `KernelBounded.iterateCoordDerivBdd` — **`KernelBounded` is
  closed under coordinate derivatives.** Needed because the `P3` induction differentiates the
  *kernel* and must stay inside the hypothesis class at every step.
- `KernelBounded.foldrCoordDerivBdd` — the same through the `foldr`.

`P3`, reconciling Fréchet with the packet's fold:

- `coordDerivX_convKernel`, `iterate_coordDerivX_convKernel`, `foldr_coordDerivX_convKernel` —
  coordinate derivatives commute with the convolution, in the usual three preparatory steps: one
  coordinate, an iterate, a `foldr`.
- `iteratedCoordDerivX_convKernel` — the assembled multi-index statement.
- `coordDerivX_comp_sub`, `iterate_coordDerivX_comp_sub`, `foldr_coordDerivX_comp_sub` — the same
  three preparatory steps for translation.
- `iteratedCoordDerivX_comp_sub` — **translation invariance of the multi-derivative.** The kernel
  appears as `ϑ̂_ε (η − ξ)`, so a derivative in `η` of the shifted kernel is the shifted
  derivative.

The deliverables:

(The three `Jeps` statements — `Jeps_comp_xToEuclidean_eq_convKernel`, `contDiff_Jeps` and
`iteratedCoordDerivX_Jeps` — were **retired by the P11 slice-3 repair** and are no longer
declared. All three were consumed by `convKernel`'s hypothesis `Integrable S`, supplied by
`Seps_integrable`, i.e. by the Gaussian-times-`L²` shape of the pre-repair inner factor. The
repaired `Jeps` convolves the bare `L²` coefficient, so `contDiff_convKernel` no longer applies:
`KernelBounded`'s dominator is `M·‖S‖`, integrable exactly when `S ∈ L¹`. The statements are not
false; reproving them for `L²` data needs a Gaussian-domination kernel class and a parallel
convolution calculus, and the whole `∂^α J_ε` sub-chain they feed has no consumer once
`densityTrace_bound` goes through `HeatConv.norm_Jeps_le`. See the module docstring and the
`FiberBounds` page. **Everything else on this page is untouched and stays general**: it is
stated for an abstract `KernelBounded` kernel and an `L¹` weight.)

## Why chunk B is worth having as general infrastructure

`contDiff_convKernel` mentions no Vlasov–Poisson object: it is "convolution with a kernel whose
derivatives are uniformly bounded is smooth, and the derivative falls on the kernel". That is a
general fact about non-compactly-supported convolution, and the source flags it as such. It is
the single most reusable thing slice 5 produces.

## The `Jeps` bridge, and why it is a pullback

**`Jeps` is a convolution on `EuclideanSpace` in this repo, while `convKernel` lives on `X N`**,
so the two are related by the re-norming rather than by `rfl` as in the source. Two facts do the
work, and neither holds for a general change of variables:

- `xToEuclidean` is **measure-preserving**, so the integral transfers with no constant;
- `xToEuclidean` is **additive**, so `xToEuclidean (η − ξ) = xToEuclidean η − xToEuclidean ξ` and
  the shifted argument transfers as a shift on `X N`.

Both are special to the re-norming being a *linear* measure-preserving bijection. The two
deliverables are consequently stated for the **pulled-back fibre**, which is the form slices 5–6
want anyway: `S3RegX` is the predicate `S3RegE_of_S3RegX` consumes. See `GaussianKernelBounds`
for the full statement of that decision and `SymbolBound` for the correction it replaced.

## Compatibility notes

- Imports `Mathlib` and the slice-5 `KernelBounds` module.
- **Chunks B and `P3` are a verbatim port** — they were already on `X N` and are stated for an
  abstract `KernelBounded` kernel, so nothing needed re-typing. Only the three `Jeps` statements
  are restated, for the pullback.
- **Five `unusedSectionVars` style warnings, inherited from the source's `variable` block.** The
  block declares `[NormedSpace ℂ G] [SMulCommClass ℝ ℂ G] [CompleteSpace G]` for the whole
  section, and five lemmas about `KernelBounded` alone do not use them. `omit` clauses were tried
  and abandoned: the clean fix is to restructure the block so the heavy instances enter only at
  `convKernel`, which is a mechanical edit best done in one pass over the file rather than
  inline. Recorded rather than suppressed — these are the only new warnings in Stage 5.
- **Two `change` steps and one `simp only` beta-reduction** were needed in the hand-written
  bridge section, where the source had `rfl`: `integral_congr_ae` and `MeasurePreserving`
  rewriting leave beta-unreduced goals. The eleventh through thirteenth instances in Phase 4.
- **No `alignment:` rows.** `M008.d` carries no P00A label; it exists to support
  `eq:P00A-fiber-Wq2` in slice 6.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 2334–2634 at
  TestProject tag `phase4-reference` (`d806e17`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Restructure the `variable` block** to clear the five style warnings, as described above.
- **`convKernel` and chunk B are strong promotion candidates** — general non-compactly-supported
  convolution smoothness, mentioning no Vlasov–Poisson object. Folded into the standing
  `FiberSobolev` promotion question, but of everything in `FiberSobolev` this is the piece most
  clearly worth promoting.
