---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/RhsLimit.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsLimit
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - gevrey
  - estimate
---

# The right-hand side's decay at the landed `ε`-limit, unconditionally

## Main definitions

- `limitRhsConst` — the horizon-uniform Gevrey amplitude of the `ε`-limit's right-hand side.
- `limitRhsRate` — its horizon-uniform Gevrey rate.

## Main theorems

- `EpsilonLimitEquationSetup.continuous_f0_zeroMode` — the equilibrium fibre is continuous: `EquilibriumClass.hgrad` makes `f̂⁰` differentiable everywhere, and `hf0hat` identifies it with `f̂⁰₀(0,·)`. Not available from `RegClass`, which controls the equilibrium only in `L²`.
- `EpsilonLimitEquationSetup.norm_f0_zeroMode_exp_le` — `ass:P10a-analytic` read at the zero mode, **keeping the exponential** rather than discarding it as `EquilibriumClass.norm_f0_zeroMode_le` does.
- `limitRhsRate_pos` — the rate is positive.
- `EpsilonLimitEquationSetup.norm_unregProfileRhs_limit_le` — **the deferral `MATH-R8-time-derivative-decay`, closed**: `‖unregProfileRhs W f⁰ t â₀(t) 0 (k,η)‖ ≤ C′·e^{-λ′⟨k,η⟩^{P.s}}` on the horizon, with `C′` and `λ′ > 0` free of `t`, `k` and `η`, and **no hypothesis beyond the setup**.
- `EpsilonLimitEquationSetup.hasMixedGevreyDecay_unregProfileRhs` — `∂_t â₀(t)` lies in the joint Gevrey decay class at horizon-uniform constants.

## Mathematical role

The discharge step. `RhsClass.lean` states the decay at abstract data; here every one of those
hypotheses is supplied by the `ε`-limit's own record:

- the kernel decay and its constants are `RegClass.hW`, `hCW`, `hgam`, read at the scale `ε = 1`
  (they are scale-independent data of the licence bundle);
- the coefficient field's joint Gevrey bound is the **horizon-uniform** instance
  `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon` of `JointRegularity/Uniform.lean` — this
  is where it matters that the pair `(C,λ)` does not move with `t`, since the constant of the
  right-hand side must not either;
- the equilibrium's homogeneity is `EpsilonLimitSetup.f0_eq_zero_of_ne`, and its localization and
  regularity are `EquilibriumClass.hf0dec` and `hgrad` through `hf0hat`.

By `EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep` the bounded quantity **is** `‖∂_t â₀‖` at
every interior horizon time, so this is exactly the size bound the register entry records as absent
("and NO size bound on its right-hand side at all").

## Downstream users

`JointRegularity/TimeDeriv.lean` (differentiates the reconstruction in `(t,x,v)`) and
`JointRegularity/TimeContinuity.lean` (turns the same bound into an `η`-uniform `t`-modulus).

## Compatibility notes

**No new hypothesis.** `EquilibriumClass` is the class the headline theorem already quantifies
over, and `EpsilonLimitEquationSetup` already carries it as its field `equil`; the only thing this
module needs from it that was not already used is the *exponential* in `hf0dec`, which
`norm_f0_zeroMode_le` throws away.

**The bound is on the closed horizon `[0,T]`**, one interval wider than the equation
(`hasDerivAt_limitCoeffRep` is stated on the open `(0,T)`), because the bound does not need the
equation — only the decay of the objects that make up the right-hand side.

## Deferred tasks

None. This module closes `MATH-R8-time-derivative-decay`.
