---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseUniform.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseUniform
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - uniform-convergence
  - trace
---

# Horizon-uniform convergence, jointly in `(t, k, η)`

## Main theorems

- `EpsilonLimitSetup.uniformCauchySeqOn_regZeroMoment_prod` — the landed sup-norm Cauchy estimate
  read on the **whole** product of the horizon with the frequency space: its right-hand side
  already depends on the two scales alone, so the same filter argument that gives Cauchyness at one
  frequency gives it at all frequencies at once.
- `EpsilonLimitSetup.tendstoUniformlyOn_regZeroMoment_prod` — the resulting joint uniform
  convergence to `limitCoeffRep` on `Icc 0 T ×ˢ univ`.
- `EpsilonLimitSetup.tendstoUniformlyOn_regZeroMoment_curve` — **the moving-evaluation-point
  form**: along any curve of frequencies, in particular the field trace's `s ↦ (ℓ, s·ℓ)` and the
  shear's `s ↦ (k − ℓ, η − s·ℓ)`, the convergence is uniform on `[0,T]`.  The fixed-frequency
  `tendstoUniformlyOn_limitCoeffRep` of `PointwiseRep.lean` says nothing about either curve.
- `EpsilonLimitSetup.norm_Seps_regZeroMoment_le` — the Gaussian regularizer does not increase the
  scale-uniform sup bound, its symbol being bounded by one.
- `EpsilonLimitSetup.norm_fieldCoeff_reg_le` — the **regularized** twin of
  `norm_bareFieldCoeff_reg_le`: `‖𝓕_ε[â₀^ε](t, m)_j‖ ≤ C·⟨m⟩^{−q₀}` with the same amplitude,
  uniformly in the scale, from `reg_fieldModeBounds`'s weighted-`ℓ²` clause and `xlowNorm_reg_le`.
- `EpsilonLimitSetup.tendstoUniformlyOn_bareFieldCoeff` — the bare fields converge to the bare
  field of the canonical representative uniformly on the horizon (the moving-point convergence at
  the trace curve, times the fixed symbol `−i ℓ_j Ŵ(ℓ)`).
- `EpsilonLimitSetup.tendstoUniformlyOn_fieldCoeff` — the same for the **regularized** fields; the
  regularizer's own error `norm_fieldCoeff_sub_bare_le` is bounded by a scale-only quantity, so it
  transfers with no new estimate.

## Mathematical role

Stage D′ of `_formalization/p15e_nonlinear_graph_pointwise_replan.md` differentiates the limiting
representative through `hasDerivAt_of_tendstoUniformlyOn`, which needs the convergence of the
right-hand side of `eq:reg-profile` to be **uniform in the time**.  Both terms of that right-hand
side evaluate the moment at points that move with the time — `â₀(s, ℓ, s·ℓ)` in the field trace and
`â₀(s, k−ℓ, η−s·ℓ)` in the shear — so the fixed-frequency uniformity of Stage A′ is not enough.
This module spends the full three-way uniformity that
`EpsilonLimitSetup.norm_regZeroMoment_sub_le_uniform` already contains, and adds the regularized
field's internal-mode decay so that Tannery's theorem can run directly on `regQuad` with no detour
through the bare field.

**Scope: `alpha = 0` only**, the locked scope of the replan; see `PointwiseRep.lean`'s page.

No `alignment:` row is claimed by this module: every declaration is an exact helper, and the
source-labelled statement (`eq:unreg-profile`) lands in `PointwiseEquation.lean`.

## Downstream users

`PointwiseQuad.lean` and `PointwiseEquation.lean`.

## Deferred tasks

None opened by this module.
