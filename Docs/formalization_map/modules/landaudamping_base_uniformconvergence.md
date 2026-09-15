---
module_path: LandauDamping/Base/UniformConvergence.lean
import_path: LandauDamping.Base.UniformConvergence
namespace: LandauDamping
dependency_layer: FunctionalAnalysis
status: production
source: p15-epsilon-limit-scattering
tags:
  - uniform-convergence
  - tannery
  - dominated-convergence
  - promotion-candidate
---

# Uniform-limit algebra for complex-valued families

## Main theorems

- `tendstoUniformlyOn_of_norm_sub_le` — a vanishing uniform perturbation does not change a uniform
  limit: if `F i → G` uniformly on `S` and `‖F' i x − F i x‖ ≤ c i` on `S` with `c i → 0`, then
  `F' i → G` uniformly on `S`.
- `tendstoUniformlyOn_of_const` — a family that does not move converges uniformly to itself; the
  degenerate factor of every product in which only one side carries the index.
- `tendstoUniformlyOn_const_mul` — uniform convergence survives multiplication by a fixed scalar.
- `tendstoUniformlyOn_mul_of_bounded` — **products**: `ℂ` is not a uniform multiplicative group, so
  the analogue of Mathlib's `TendstoUniformlyOn.mul` (which lives in `IsUniformGroup`) is false
  without a bound; the hypothesis is a single constant bounding both limits on `S`.
- `tendstoUniformlyOn_finset_sum` — finite sums, by induction on the `Finset` with
  `TendstoUniformlyOn.add`.
- `tendstoUniformlyOn_tsum_of_dominated` — **the uniform Tannery theorem**: termwise uniform
  convergence together with one summable majorant valid at every parameter, for the whole family
  and for the limit, gives uniform convergence of the sums.

## Mathematical role

The uniform-parameter analogue of `tendsto_tsum_of_dominated_convergence`, plus the multiplicative
algebra it needs. Mathlib carries the uniform algebra of a uniform *group*
(`TendstoUniformlyOn.add`), the Weierstrass M-test over the `Finset` filter
(`tendstoUniformlyOn_tsum`) and the derivative-passage theorem
(`hasDerivAt_of_tendstoUniformlyOn`), but not the product or infinite-sum algebra with `Tendsto`
replaced by `TendstoUniformlyOn` throughout.

## Compatibility notes

**General-purpose, and staged for promotion.** Nothing here mentions Landau damping; all six
statements belong beside `Mathlib/Analysis/Normed/Group/FunctionSeries.lean` in `AnalysisBase`.
They are stated at `ℂ` rather than at a general normed field because every call site in this
repository is complex-valued and the elaborator is cheaper for it; the proofs use nothing beyond
`NormedField`/`NormedAddCommGroup`. See `_formalization/analysisbase_promotion_ledger.md`.

No `alignment:` row is claimed: no statement here corresponds to any labelled statement of the
source. The page `source:` records only which packet commissioned the file.

## Downstream users

`LandauDamping/Limit/EpsilonLimit/PointwiseUniform.lean`,
`LandauDamping/Limit/EpsilonLimit/PointwiseQuad.lean` and
`LandauDamping/Limit/EpsilonLimit/PointwiseEquation.lean` — the Stage D′ route to
`eq:unreg-profile`, which replaces the plan's dominated-convergence-plus-FTC argument by a uniform
passage to the limit of the derivatives.

## Deferred tasks

`ANALYSISBASE-P15E-uniform-convergence-promotion` — move the six statements to `AnalysisBase`.
