---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseShear.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseShear
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - profile-equation
  - nonlinear
  - convergence
---

# The quadratic (shear) term passes to the limit at `alpha = 0`

## Main definitions

- `zeroMomentSupConst`, `zeroMomentSupConst_nonneg` — the scale-uniform sup bound
  `C_sup(d, ⌊m⌋, q0) · M` on a zeroth velocity moment of `X_low`-size at most `M`, and its
  positivity.
- `bareFieldDecayConst`, `bareFieldDecayConst_nonneg` — the amplitude
  `fieldL2Const(d, ⌊m⌋, q0, C_W, gamma) · M` of the internal-mode decay `⟨m⟩^{-q0}` of the bare
  field of such a moment, and its positivity.
- `shearTailConst` — the amplitude of the shear majorant: `d` components, each carrying one field
  amplitude, one streaming symbol `‖eta - t·k‖` and one moment sup bound.
- `shearTailMajorant` — Stage C′, item 7: a fixed summable function of the internal mode `l`,
  depending on `(k, eta)` and `t` but **not** on the regularization scale, dominating every term of
  the `alpha = 0` shear sum at every scale and at the limit.

## Main theorems

- `EpsilonLimitSetup.M_nonneg`, `EpsilonLimitSetup.xlowNorm_reg_le`, `EpsilonLimitSetup.sum_sqrt_fibreSq_le` — the scale-uniform `X_low` budget at the estimate
  order `q0`, descended from `RegClass.hbound` (stated one Sobolev order higher) by
  `xlowNorm_mono_exponent`.
- `EpsilonLimitSetup.norm_regZeroMoment_le` — the first uniform bound: `‖a_0^eps(t, m, xi)‖` is
  bounded uniformly in the scale, the lattice mode and the velocity frequency, by the pointwise
  Sobolev sup embedding `FieldTrace.fiber_sup_le_moment_sum_on` composed with the `X_low` budget.
- `EpsilonLimitSetup.norm_limitCoeffRep_le` — the same bound at the limiting representative.
- `EpsilonLimitSetup.bracket_rpow_mul_norm_bareTrace_reg_le` — the trace bound at the moving point
  `eta = t·k`, in the shape the landed weighted-`l2` field estimate consumes as its `htrace` slot.
  This is `bracket_rpow_mul_norm_bareTrace_le` with the **truncated** naming predicate, since a
  `RegProfileSolution` carries `IsVelocityMomentFamilyOn`, not the full `IsVelocityMomentFamily`.
- `EpsilonLimitSetup.norm_bareFieldCoeff_reg_le` — the second uniform bound: the bare field of a
  regularized zeroth moment decays like `⟨m⟩^{-q0}` in the internal mode, with a scale-independent
  amplitude.
- `EpsilonLimitSetup.norm_bareFieldCoeff_limit_le` — the same decay at the limit.
- `summable_shearTailMajorant` — the majorant is summable.
- `norm_shearTerm_dtMul_le_of_bounds` — Stage C′, item 7: the termwise domination, stated at an
  arbitrary **pair** of data (a field family `E` and a streaming datum `c`) obeying the two uniform
  bounds, because it is used at every positive scale, at the limit, and — with `E` and `c` genuinely
  different — at the *regularized* quadratic term of `eq:reg-profile`, whose Gaussian regularizer
  sits on the streaming factor only (`PointwiseQuad.lean`).
- `norm_shearTerm_dtMul_le` — the `(E, c) := (𝓕[b], b)` instance of the previous statement, the one
  the pointwise limit of the *unregularized* quadratic term consumes.
- `tsum_compl_norm_shearTerm_le` — item 7 in tail form: outside any finite mode set, the shear tail
  is at most the tail of the majorant, whose value mentions no datum.
- `exists_finset_shearTailMajorant_tsum_lt`, `EpsilonLimitSetup.exists_internalModeCutoff_forall_shearTail_lt` — Stage C′, item 8: a
  *single* finite set of internal lattice modes outside which the shear tail is below any
  prescribed tolerance, simultaneously at every positive scale and at the limit.
- `EpsilonLimitSetup.shearDot_dtMul_tendsto` — Stage C′, item 9: the `alpha = 0` shear product
  converges pointwise at every frequency, by Tannery's theorem
  (`tendsto_tsum_of_dominated_convergence`) on the internal-mode sum.
- `EpsilonLimitSetup.unregQuad_zero_tendsto` — item 9 in the source's own name, via
  `unregQuad_zero`.

## Mathematical role

Stage C′ of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`, and the packet's principal
analytic step.  `eq:unreg-profile`'s quadratic term at the zeroth velocity moment is
`shearDot t (F[a_0]) (D_t a_0)` (`unregQuad_zero`), an infinite sum over internal lattice modes
both of whose factors move with the scale.  The content here is a **scale-uniform summable
majorant** for that sum's terms, which reduces the passage to the limit to Tannery's theorem.

Three ingredients, each an instance of the `alpha = 0` sup embedding or a landed field estimate:

1. the moment sup bound, uniform in scale, mode and velocity frequency;
2. the field's internal-mode decay `⟨m⟩^{-q0}`, obtained from the landed weighted-`l2` field bound
   `bareFieldCoeff_l2_weighted_le_xlowNorm_of_trace` read at a single mode (one term of a
   nonnegative summable series is at most its sum);
3. shear invariance of the streaming symbol (`Nonlinear.dtSymbol_shift`), which makes the `D_t`
   factor the **constant** `i(eta - t·k)` rather than something growing with the internal mode.

**Why the `l2` half of `eq:P15a-aniso` and not the `l1` half.**  The exponent must exceed the
dimension for `∑_m ⟨m⟩^{-exponent}` to converge, and `q0Admissible` gives exactly `d < q0`.  The
weighted-`l1` route (`bareFieldCoeff_mode_sum_le`) only reaches `⟨m⟩^{-N}` for naturals
`N < q0 + gamma - d/2`, which is not above `d` in general; so it produces a uniform `l1` bound but
no pointwise summable dominator, and a uniform `l1` bound alone does not survive a limit (mass can
escape to infinity).  This is the one place in the stage where the choice of estimate is
load-bearing rather than cosmetic.

**Scope: `alpha = 0` only**, the locked scope decision of the replan's DECISION section; see
`PointwiseRep.lean`'s page for why no retained `alpha != 0` admits this route.

No `alignment:` row is claimed: every declaration here is an exact helper, and the replan's
source-labelled statement (`eq:unreg-profile`, Stage D′ item 14) is not reached until a later
stage.  When it lands, its page must record the `alpha = 0` scope restriction as its `divergence:`
text.

## Downstream users

Stages D′–E′ of the pointwise replan.  `PointwiseUniform.lean` and `PointwiseQuad.lean` upgrade
this module's frozen-time convergences to horizon-uniform ones and remove the Gaussian regularizers;
`PointwiseEquation.lean` combines them with `PointwiseLinear.lean`'s item 6 into convergence of the
full right-hand side and differentiates the limit; `EpsilonLimit/Main.lean` carries the resulting
equation as a record field.  Note that the passage to the limit is **not** the plan's
dominated-convergence-plus-FTC one — see `PointwiseEquation.lean`'s page.

## Deferred tasks

None opened by this module.  `MATH-P15E-nonlinear-graph-identification` was **narrowed at
Stage E′ to `alpha != 0`**, the residue this pointwise route does not reach; the `alpha = 0` half is
closed and recorded, with its declarations, as `MATH-P15E-zero-moment-pointwise-equation-closed`.
