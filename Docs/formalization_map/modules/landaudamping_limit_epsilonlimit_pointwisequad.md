---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseQuad.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseQuad
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - nonlinear
  - tannery
  - uniform-convergence
---

# The regularized quadratic term passes to the unregularized one at `α = 0`

## Main definitions

- `shearTailConstOn`, `shearTailMajorantOn` — the **horizon-uniform** shear majorant:
  `PointwiseShear.lean`'s `shearTailConst`/`shearTailMajorant` with the streaming factor
  `‖η − s·k‖` replaced by its horizon bound `‖η‖ + T‖k‖`, so that nothing depends on the time.

## Main theorems

- `norm_sepsSymbol_sub_one_le` — the Gaussian symbol differs from `1` by at most `ε²⟨k,η⟩²`
  (`1 − e^{−x} ≤ x`).
- `tendstoUniformlyOn_sepsSymbol` — the Gaussian symbol tends to `1` uniformly along any curve of
  frequencies with a bounded mixed bracket.
- `norm_shift_le_of_mem_Icc` — the shift `η − s·k` stays in a bounded set for `s ∈ [0,T]`.
- `summable_shearTailMajorantOn` — summability of the horizon-uniform majorant, again from
  `q0Admissible`'s `d < q₀`.
- `shearTailMajorant_le_on` — inside the horizon the time-dependent majorant is dominated by the
  horizon-uniform one.
- `EpsilonLimitSetup.norm_shearTerm_reg_le_on` — every summand of the **regularized** `α = 0` shear
  sum is dominated by the horizon-uniform majorant, at every positive scale and every horizon time.
  The two data of `norm_shearTerm_dtMul_le_of_bounds` are genuinely different here: the field is
  the regularized `𝓕_ε` and the streaming datum is `S_ε â₀`.
- `EpsilonLimitSetup.norm_shearTerm_limit_le_on` — the same domination at the limiting datum.
- `EpsilonLimitSetup.tendstoUniformlyOn_shearTerm_reg` — uniform convergence of one internal-mode
  summand: after `Nonlinear.dtSymbol_shift` it is a product of three uniformly convergent, uniformly
  bounded factors.
- `EpsilonLimitSetup.tendstoUniformlyOn_regQuad` — **the module's headline**: `regQuad` converges to
  `unregQuad` at the canonical representative, uniformly on the horizon, at every fixed frequency.

## Mathematical role

`PointwiseShear.lean` passes the *bare* quadratic term to the limit; the Duhamel identity of
`eq:reg-profile` contains `regQuad ε W t b = S_ε(𝓕_ε[b](t)·𝒟ₜ(S_ε b))`, which carries the Gaussian
symbol twice and the regularized field rather than the bare one.  This module removes all three
regularizers at once, and does so **uniformly on the horizon** because the Stage D′ route to
`eq:unreg-profile` is `hasDerivAt_of_tendstoUniformlyOn` rather than dominated convergence plus
FTC-1 (see `PointwiseEquation.lean`'s page for why the FTC route is not available).

The internal-mode sum is passed to the limit by the **uniform** Tannery theorem
`tendstoUniformlyOn_tsum_of_dominated` against `shearTailMajorantOn`; the outer Gaussian symbol is a
bounded factor tending uniformly to one.

**Scope: `alpha = 0` only**, the locked scope of
`_formalization/p15e_nonlinear_graph_pointwise_replan.md`.

No `alignment:` row is claimed by this module: every declaration is an exact helper, and the
source-labelled statement (`eq:unreg-profile`) lands in `PointwiseEquation.lean`.

## Downstream users

`PointwiseEquation.lean`.

## Deferred tasks

None opened by this module.
