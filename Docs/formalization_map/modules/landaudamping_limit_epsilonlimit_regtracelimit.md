---
module_path: LandauDamping/Limit/EpsilonLimit/RegTraceLimit.lean
import_path: LandauDamping.Limit.EpsilonLimit.RegTraceLimit
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: p15-epsilon-limit-scattering
tags:
  - landau-damping
  - r11
  - epsilon-limit
  - regularizer
  - density
---

# `LandauDamping/Limit/EpsilonLimit/RegTraceLimit.lean`

R11 **Part B**: the **regularized** density trace `rho_eps = J_eps a_eps` and the **bare** one
`a_eps` have the same `eps -> 0` limit.

## Main definitions

- `jErrConstA`, `jErrConstB` — the two `eps`-free amplitudes of the regularizer-minus-identity
  trace error, functions of `(d, q0, M)` alone.

## Main theorems

- `jErrConstA_nonneg`, `jErrConstB_nonneg` — nonnegativity.
- `EpsilonLimitSetup.sum_sqrt_fibreSq_shift_le` — the shifted fibre sum at the estimate order is
  at most the class constant, uniformly in the scale.
- `EpsilonLimitSetup.sum_sqrt_fibreSq_mid_le` — the same at the intermediate order, from
  `Limit.RegClass.hboundMid`.
- `EpsilonLimitSetup.norm_Jeps_sub_self_le_uniform` — the **diagonal** regularizer-minus-identity
  bound: the profile moves with the scale and the amplitudes do not.
- `EpsilonLimitSetup.densityTrace_scaleSeq_tendsto` — the convergence
  `rho_{eps_n}(t,k) -> Limit.EpsilonLimitSetup.limitDensityCoeff t k`.
- `positiveScaleSeq_le_one` — the canonical scale sequence lies in `(0,1]`.
- `EpsilonLimitSetup.limit_rhoMass_le_reg` — the Fatou passage, in the junk-free `ENNReal` mass
  form.
- `EpsilonLimitSetup.limit_Rho_eps_le_reg` — the same, as a real bound on `Rho_eps`.

## Mathematical role

Every `eps`-uniform **density** bound this repository proves is a bound on the *regularized*
trace: P14's closure bounds `Rho_eps` at `LandauDamping.GlobalData13.rho`, which is pinned to
`FieldTrace.densityTrace eps ((S eps).a t 0) t k = J_eps a_eps(k, tk)`, because that is the
density the regularized equation is written with. The landed Fatou passage
`Limit.EpsilonLimitSetup.limit_Rho_eps_le`, on the other hand, consumes a bound on the **bare**
trace `a_eps(t,k,tk)`, because that is the sequence whose pointwise convergence to the limit is
landed (`Limit.EpsilonLimitSetup.regDensityCoeff_scaleSeq_tendsto`). The two could not be
composed, and that — not any missing estimate — is why
`Limit.ScatteringData.rhoBound`/`rhoTail` had no supplier at the `eps` limit.

The gap is closed by an estimate that was already in the tree.
`Limit.latticeBracket_rpow_mul_norm_Jeps_sub_self_le` bounds the mode-wise error
`<k>^{q0}||J_eps b(k,eta) - b(k,eta)||` by `C eps` plus `C' eps^{p_mid - q0}`, with coefficients
that are fibre `L^2` masses of `b` at one mode. `Limit.EpsilonLimitSetup.Jeps_fixedProfile_tendsto`
already reads it at a **fixed** profile. The only thing the diagonal version needs is that those
fibre masses are bounded **uniformly in the scale**, and they are: they are `X_low` and `X_mid`
quantities of the regularized solution, which `Limit.RegClass.hbound` and
`Limit.RegClass.hboundMid` cap by the class constant `M` at every scale. That is precisely what
an `Limit.EpsilonLimitSetup` carries.

## Interval and regime

Every horizon time `t in [0,T]`, every lattice mode, every scale in `(0,1]`; the budget
`d/2 + 2 <= floor m`, which is the one-derivative room the heat half of the error spends and is
implied by the public moment order `m > d + 4`.

## Downstream users

`Limit/EpsilonLimit/GlobalDensityTail.lean`, hence `Limit.ScatteringData.rhoBound` and
`rhoTail` at the global coefficient carrier.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The three licences of `limit_rhoMass_le_reg` (fibrewise time-measurability, finiteness of the
  regularized mass, and the `eps`-uniform `Rho_eps` bound) are hypotheses here; they are
  discharged at the call site from `LandauDamping.GlobalData13.hrhomeas`, `hfinRho` and P14's
  closure, all exported by `Limit.exists_uniform_fieldCoeff_bound_of_classes`.
