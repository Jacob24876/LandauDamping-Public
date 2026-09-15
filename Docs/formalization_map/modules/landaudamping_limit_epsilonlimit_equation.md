---
module_path: LandauDamping/Limit/EpsilonLimit/Equation.lean
import_path: LandauDamping.Limit.EpsilonLimit.Equation
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - equation
  - duhamel
alignment:
  - label: eq:reg-profile
    declaration: EpsilonLimitEquationSetup.regDuhamel
    status: proved
  - label: eq:unreg-profile
    declaration: EpsilonLimitEquationSetup.limit_closedFiniteMomentEquation
    status: partial
    divergence: "The completed finite-moment carrier is proved to be the uniform closure of exact positive-scale Duhamel solutions. Identification of the closed top-order nonlinear graph with the explicit pointwise unregularized right-hand side is not asserted."
---

# Time-regularity data for the epsilon-limit equation

## Main definitions

- `EpsilonLimitEquationSetup`, `unregProfileRhs`, `IsClosedFiniteMomentEquationOn` — the construction's interval-integrability output together with the equilibrium's admissibility, the explicit unregularized retained-moment right-hand side, and the equation notion stable under completion.

## Main theorems

- `EpsilonLimitEquationSetup.regDuhamel`, `unregProfileRhs_apply`, `EpsilonLimitEquationSetup.limit_closedFiniteMomentEquation` — the exact regularized Duhamel identity, the defining unregularized formula, and closure of the exact equations along a positive scale sequence.

## Mathematical role

Separates genuine construction output from analytic stability estimates and prevents an invalid
fundamental-theorem-of-calculus inference from pointwise differentiability alone.

## Compatibility notes

`EpsilonLimitEquationSetup` gained a second field, `equil`, at the P15E Stage E′ landing: the
shared equilibrium is admissible in the project's own sense, `Limit.EquilibriumClass`
(`ass:P07-f0` + `ass:P10a-analytic` + `eq:P10a-star`), the same class the headline theorem
quantifies over. It is spent on exactly one consequence,
`EquilibriumClass.norm_f0_zeroMode_le` — the sup bound `‖f̂⁰₀(0, ξ)‖ ≤ C_{f⁰}` on the equilibrium's
velocity fibre — which is what bounds the background multiplier `(∇_v f̂⁰)₀` of the limiting
profile equation at its *moving* evaluation point `η − s·k`. `RegClass` controls the equilibrium
only in `L²` (`hf0`, `hf0bound`, `hf0boundOne`) and carries an `S3RegX` bundle for the solution
fibre alone, so the sup bound is not available from the licence bundle; it is available from
equilibrium admissibility, which is not new mathematics and has a nondegenerate witness
(`Limit.equilibriumClass_gaussian`). This is what discharged the packet's
`MATH-P15E-equilibrium-fibre-sup`.

## Downstream users

The assembled finite-moment Gevrey limit.

## Deferred tasks

- `MATH-P15E-nonlinear-graph-identification` — **narrowed at Stage E′ to `alpha != 0`**: identify the closed nonlinear graph with `unregProfileRhs` at every retained multi-index other than the zeroth. The `alpha = 0` half is closed pointwise in `EpsilonLimit/PointwiseEquation.lean` and recorded as `MATH-P15E-zero-moment-pointwise-equation-closed`.
- `MATH-P15E-equilibrium-fibre-sup` — **closed at Stage E′** by this module's new `equil` field and `EquilibriumClass.norm_f0_zeroMode_le`.
