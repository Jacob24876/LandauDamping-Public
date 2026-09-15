---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseLinear.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseLinear
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - profile-equation
  - convergence
---

# Pointwise convergence of the linear (background) term at `alpha = 0`

## Main definitions

- `EpsilonLimitSetup.f0` — the equilibrium velocity-moment family shared by every scale of an
  `EpsilonLimitSetup`, named so that the limiting equation can be written without mentioning a
  scale.  `EpsilonLimitSetup.hf0` is what makes this well defined.

## Main theorems

- `EpsilonLimitSetup.S_f0_eq` — every scale's equilibrium is the named one.
- `EpsilonLimitSetup.f0_eq_zero_of_ne` — the named equilibrium is spatially homogeneous, hence
  supported on the zero mode.
- `gradVCoeff_eq_zero_of_homogeneous` — a homogeneous equilibrium's velocity gradient also lives on
  the zero mode: both summands of `gradVCoeff` carry a factor `f0` at some multi-index.
- `shearDot_gradVCoeff_of_homogeneous` — the background shear sum is a **finite** sum over `Fin d`.
  This is `shearDot_of_homogeneous` at the velocity gradient; no summability hypothesis is needed,
  because a `tsum` with one surviving term is that term.
- `EpsilonLimitSetup.regBg_zero_tendsto` — Stage B′, item 6: the linear summand of
  `eq:reg-profile` converges pointwise at every frequency to the corresponding summand of
  `eq:unreg-profile` evaluated at the canonical continuous representative `limitCoeffRep`.

## Mathematical role

Stage B′ of `_formalization/p15e_nonlinear_graph_pointwise_replan.md`.  Of the two summands of the
regularized profile equation's right-hand side, this is the cheap one, and the module records
precisely *why* it is cheap: the second factor `gradVCoeff f0 0` is the coefficient field of
`∇_v f⁰`, `f⁰` is spatially homogeneous, and the homogeneous collapse turns the infinite
internal-mode `tsum` into a `Fin d`-sum before any analysis happens.  What remains is `d` products
of an already-proved convergent field mode (`EpsilonLimitSetup.regFieldCoeff_tendsto`, identified
with the bare field by `EpsilonLimitSetup.limitFieldCoeff_eq_bare`) against fixed,
scale-independent data.

The genuine internal-mode tail estimate that the *quadratic* summand needs is
`PointwiseShear.lean`'s content, not this module's; this module deliberately contains no estimate.

**Scope: `alpha = 0` only** for the convergence statement, the locked scope decision of the
replan's DECISION section (see `PointwiseRep.lean`'s page for why no retained `alpha ≠ 0` admits
this route).  The homogeneous-collapse lemmas themselves are `alpha`-free and are stated at every
multi-index.

No `alignment:` row is claimed: every declaration here is an exact helper, and the replan's
source-labelled statement (`eq:unreg-profile`, Stage D′ item 14) is not reached until a later
stage.

## Downstream users

Stages C′–E′ of the pointwise replan: `PointwiseShear.lean` (which imports this module for
`EpsilonLimitSetup.f0` and the shared setup), `PointwiseEquation.lean`, and `EpsilonLimit/Main.lean`,
all landed.

## Deferred tasks

None opened by this module.  `MATH-P15E-nonlinear-graph-identification` was **narrowed at
Stage E′ to `alpha != 0`**, the residue this pointwise route does not reach; the `alpha = 0` half is
closed and recorded, with its declarations, as `MATH-P15E-zero-moment-pointwise-equation-closed`.
