---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseRep.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseRep
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - trace
  - uniform-convergence
---

# Continuous pointwise representative of the limiting zeroth moment

## Main definitions

- `EpsilonLimitSetup.limitCoeffRep` — the canonical pointwise zeroth-moment representative,
  reindexed by a real time and totalized by zero outside the horizon `[0,T]`.  Inside the horizon
  it is exactly `EpsilonLimitSetup.limitZeroMoment`; the real index is what the downstream
  `HasDerivAt` statement needs.

## Main theorems

- `EpsilonLimitSetup.norm_regZeroMoment_sub_le_uniform` — the horizon-uniform sup-norm Cauchy
  estimate on `[0,T]`: `Field.lean`'s fixed-time Sobolev trace bound (whose constant
  `Csup d ⌊P.m⌋ 0 0 q0` is already free of `t`, `k`, `η`) composed with `reg_cauchy_uniform`'s
  single scalar `X_low` majorant.
- `EpsilonLimitSetup.uniformCauchySeqOn_regZeroMoment_index` — uniform Cauchyness along the
  **full** positive-scale filter `𝓝[Ioi 0] 0` over an **arbitrary** family of horizon points
  `i ↦ (t(i), k(i), η(i))`. Nothing about the family matters, because the scalar majorant of
  `norm_regZeroMoment_sub_le_uniform` depends on the two scales alone.
- `EpsilonLimitSetup.uniformCauchySeqOn_regZeroMoment` — item 3 proper: the time-varying case of
  the previous, at frozen `(k, η)`, on `[0,T]`.
- `EpsilonLimitSetup.limitCoeffRep_of_mem` — inside the horizon the totalized representative is the
  landed fixed-time one.
- `EpsilonLimitSetup.regZeroMoment_tendsto_limitCoeffRep` — pointwise convergence to the
  representative at every horizon time.
- `EpsilonLimitSetup.tendstoUniformlyOn_limitCoeffRep` — that convergence is uniform on `[0,T]`.
- `EpsilonLimitSetup.continuousOn_regZeroMoment` — each regularized zeroth moment is continuous in
  time, since `RegProfileSolution.heqn` differentiates it at every nonnegative time.
- `EpsilonLimitSetup.continuousOn_limitCoeffRep` — Checkpoint A′: continuity in time of the limit,
  the property the generic `L²` representative `xlowCoeffRep` cannot supply and the one the later
  FTC step consumes.
- `EpsilonLimitSetup.limitCoeffRep_ae_eq_xlowCoeffRep` — the bridge back to the abstract carrier,
  letting later stages cite the already-landed `Field`/`Bounds`/`Moments` results (all stated
  through `xlowCoeffRep`/`limitMoment`) without re-deriving them pointwise.

## Mathematical role

Stage A′ of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`.  `Field.lean` chooses a
pointwise limit of the regularized zeroth velocity moments at each **fixed** time, which is enough
to identify the limiting field but carries no modulus of continuity in `t`, so the limit cannot be
differentiated.  This module supplies the horizon-uniform half, producing a genuinely continuous
representative — the correctness-critical prerequisite for the pointwise `HasDerivAt`-shaped
limiting equation.

**Scope: `alpha = 0` only.**  Every statement reads the multi-index as literally `0`.  This is the
locked, human-approved scope decision recorded in the replan's DECISION section: `RegClass`'s
smoothness bundle (`hS3`) and the dimension arithmetic `d < 2⌊P.m⌋` (`RegClass.hq`) are exactly
tight at `alpha = 0` and fail for `|alpha| ≥ 1`, so no retained `alpha ≠ 0` admits this route.
`IsClosedFiniteMomentEquationOn` remains the equation notion at every other retained index and is
neither replaced nor narrowed here.

No `alignment:` row is claimed by this module: every declaration is an exact helper, and the
source-labelled statement of the replan (`eq:unreg-profile`, Stage D′ item 14) is reached in
`PointwiseEquation.lean`, whose page carries the row and records the `alpha = 0` scope restriction
and the `t > 0` interval as its `divergence:` text.

## Downstream users

Stages B′–E′ of the pointwise replan: `PointwiseLinear.lean`, `PointwiseShear.lean`,
`PointwiseUniform.lean`, `PointwiseQuad.lean`, `PointwiseEquation.lean` and `EpsilonLimit/Main.lean`,
all landed.

## Deferred tasks

None opened by this module.  `MATH-P15E-nonlinear-graph-identification` was **narrowed at
Stage E′ to `alpha != 0`**, the residue this pointwise route does not reach; the `alpha = 0` half is
closed and recorded, with its declarations, as `MATH-P15E-zero-moment-pointwise-equation-closed`.
