---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/EquationDeriv.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.EquationDeriv
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - velocity-moments
  - equation
  - uniform-convergence
---

# `eq:unreg-profile` at every retained moment, from the `α = 0` equation

## Main theorems

- `norm_slope_sub_deriv_le_of_second` — the first difference quotient is within `M·|h|` of the derivative, `M` a bound on the second derivative over the segment; two applications of `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.
- `hasDerivAt_moment_step` — **the commutation step**: from the equation at `δ` at every velocity frequency, the naming identity at `δ`, one `η`-derivative of the right-hand side at `δ` and at `δ + e_i`, and a bound at `δ + 2e_i`, the equation holds at `δ + e_i`.
- `hasDerivAt_moment_of_zeroth` — **the induction**: `eq:unreg-profile` at every retained moment with `|γ| + 1 ≤ N`, from the equation at `γ = 0` and the naming identity.

## Mathematical role

With the naming identity in hand `â_γ` **is** `i^{−|γ|}∂_η^γ â₀`, so the `γ`-th equation is forced
to be the `γ`-fold `η`-derivative of the zeroth one — but only once `∂_t` and `∂_η` are known to
commute on this family, and that is not free: the limiting fibre is differentiable only as far as
the moment budget reaches and is never known to be `C^∞`, so no Clairaut/Schwarz theorem applies.

The obvious route is Duhamel — integrate the `γ = 0` equation in time, differentiate under the time
integral in `η`, run FTC-2 back. That needs interval integrability, a dominating function for the
`η`-derivative, **and** continuity in time of the differentiated right-hand side: three separate
developments, the last of which (`JointRegularity/TimeContinuity.lean`) exists only at `γ = 0`.

The route taken instead uses `hasDerivAt_of_tendstoUniformlyOn` a second time, with the
approximating family indexed by the **`η`-difference-quotient step** `h` rather than by the
regularization scale. `f_h(s) = (â_γ(s,k,η+h e_i) − â_γ(s,k,η))/h` differentiates in `s` by the
inductive hypothesis read at two frequencies; it converges pointwise in `s` to `i·â_{γ+e_i}(s,k,η)`,
which is the naming identity read as a slope; and its derivatives converge to `i·R_{γ+e_i}(s,η)`
**uniformly in `s`**, by a second-order Taylor estimate whose only input is a bound on `R_{γ+2e_i}`
on the horizon. No continuity in time, no integrability, no integral at all — which is why the
packet's analytic cost is two extra moment orders and nothing else.

## Downstream users

`HkmClass/MomentEquation.lean` (the instantiation at the `ε` limit).

## Compatibility notes

The conclusion inherits the **open** horizon interval from its `hbase` hypothesis; at the `ε` limit
that is `PointwiseEquation.lean`'s disclosed restriction and register entry
`MATH-P15E-pointwise-equation-endpoints`, not a new one.

The module is stated for an abstract family `A : (Fin d → ℕ) → ℝ → MixedCoeffField d d` with the
five inputs as hypotheses, so nothing about the `ε`-limit construction is baked in; the
equilibrium's retained moments enter as `hf0bd`/`hf0line`, which is where the packet's one genuinely
new hypothesis lives.

## Deferred tasks

None here; the equilibrium hypotheses are recorded at the point where they are first assumed
against a concrete equilibrium, in `HkmClass/LimitEquation.lean` and
`MATH-R9-equilibrium-higher-moments`.
