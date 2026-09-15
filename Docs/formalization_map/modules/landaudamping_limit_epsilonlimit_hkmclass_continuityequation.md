---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/ContinuityEquation.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.ContinuityEquation
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-continuity
    declaration: EpsilonLimitEquationSetup.hasDerivAt_bareTrace_limitMomentRep
    status: partial
    divergence: "The identity is obtained with the right-hand side `+i * sum_j k_j a_{e_j}(t, k, tk)`, i.e. with the sign of the source's `-i` FLIPPED, because this repository's velocity-moment naming convention is `d_eta^beta a_alpha = i^{|beta|} a_{alpha+beta}` while its trace line `eta = +t*k` and shear shift `eta - t*l` pin the velocity Fourier convention to `e^{-i<eta,v>}`; under those two together `a_alpha` is `(-1)^{|alpha|}` times the mixed Fourier coefficient of `v^alpha f`. It is also obtained on the OPEN horizon `(0,T)` rather than at every `t >= 0`, and for the epsilon-limit family rather than for an arbitrary `Limit.ScatteringData` instance. See `MATH-R10-continuity-sign-convention`."
  - label: eq:P15-continuity
    declaration: EpsilonLimitEquationSetup.deriv_bareTrace_limitMomentRep
    status: partial
    divergence: "The `deriv` form of the same statement, carrying the same three differences: the sign of the right-hand side is `+i` rather than `-i` (a naming-convention correction, see `MATH-R10-continuity-sign-convention`), the interval is the open horizon `(0,T)`, and the family is the epsilon limit rather than an arbitrary `Limit.ScatteringData`."
tags:
  - epsilon-limit
  - velocity-moments
  - scattering
  - equation
---

# The continuity equation for the density trace, derived from the profile equation

## Main definitions

- `limitRhsLineConst` — the amplitude of the trace-line bound on `eq:unreg-profile`'s `α = 0` right-hand side: the field's `ℓ¹` lattice mass times the sum of the two sup bounds it multiplies.

## Main theorems

- `unregProfileRhs_zero_onLine` — **the `α = 0` right-hand side of `eq:unreg-profile` vanishes identically on the trace line `η = t·k`**, for every kernel, every time and every coefficient family, assuming only that the equilibrium is spatially homogeneous.
- `hasDerivAt_bareTrace_of_profileEquation` — the time slot contributes nothing to the derivative of the bare density trace: if the family solves the `α = 0` equation on `(0,T)` and its right-hand side is dominated by `C‖η − r·k‖`, the trace has exactly the derivative of the frozen-time profile along the trace line.
- `hasDerivAt_onLine_of_fderiv_naming` — the frozen-time derivative along the trace line, evaluated by the naming identity: `i·Σ_j k_j a_{e_j}`.
- `limitRhsLineConst_nonneg` — positivity of the named constant.
- `EpsilonLimitEquationSetup.norm_unregProfileRhs_le_line` — the trace-line bound `‖R_0(k,η)‖ ≤ C‖η − t·k‖` at the `ε` limit, horizon-uniform.
- `EpsilonLimitEquationSetup.hasDerivAt_bareTrace_limitMomentRep` — **`ScatteringData.hdtTrace` and `ScatteringData.hcurrent` together, at the `ε` limit**, with the value `+i·Σ_j k_j â_{e_j}(t,k,tk)`.
- `EpsilonLimitEquationSetup.deriv_bareTrace_limitMomentRep` — the same in the `deriv` spelling `ScatteringData.continuity_equation` re-exports.

## Mathematical role

`Limit.ScatteringData` carries two fields as hypotheses — `hdtTrace`, differentiability in time of
the bare density trace `s ↦ â₀(s, k, s·k)`, and `hcurrent`, which is `lem:P15-continuity` itself.
Both were previously assessed as needing new analysis: the module docstring of
`Limit/ScatteringData.lean` records that deriving `hcurrent` "would require integrating that
equation in `v` — i.e. exchanging a velocity integral with the `t`-derivative and with the shear
sum, which is the term-by-term differentiation licence `MATH-P10-shear-momentderiv` records", and
`HkmClass/NamingShift.lean`'s page records that "no `HasDerivAt` of the density trace in time
exists anywhere in this tree".

**Neither is true of this repository's formulation, and this module is the demonstration.** No
velocity integral is exchanged with anything, `MATH-P10-shear-momentderiv` is not used, and the
whole derivation is the chain rule applied to two already-landed facts.

Write `g(s) = â₀(s, k, s·k)`. Two things move with `s`, and the chain rule separates them:

    g'(t) = (∂_t â₀)(t, k, t·k)  +  Σ_j k_j (∂_{η_j} â₀)(t, k, t·k) .

The **first term vanishes identically**. Both summands of `eq:unreg-profile` at `α = 0` carry the
streaming symbol `i(η − t·k)_j` at the *outer* frequency — the background one after the homogeneous
collapse `shearDot_gradVCoeff_of_homogeneous` puts the internal sum at `ℓ = k`, the quadratic one by
the shear invariance `Nonlinear.dtSymbol_shift` (`lem:P15a-divfree`) — and that symbol is `0`
exactly on the trace line. This is the coefficient-side form of `∫ ∇_v·(E f) dv = 0`, i.e. of the
fact that the field term of the Vlasov equation is a velocity divergence, which is the *same*
mechanism `EpsilonLimit/MeanZero.lean` runs at the single total-mass mode `(0,0)` — here at every
mode, on its own trace line. The second term is the naming identity
`EpsilonLimitSetup.coordDerivX_limitMomentRep`.

## The one place the naive chain rule is not enough

Separate partial derivatives in `t` (at fixed `η`) and in `η` (at fixed `t`) do **not** by
themselves make `s ↦ â₀(s, k, s·k)` differentiable — a composition along a moving point needs joint
control. This module supplies it *quantitatively* rather than by proving joint differentiability:
`norm_unregProfileRhs_le_of_sup` at `β = 0` reads `‖R_0(r,k,η)‖ ≤ C‖η − r·k‖`, so the mean value
inequality on the segment between `s` and `t` gives

    ‖â₀(s,k,s·k) − â₀(t,k,s·k)‖ ≤ C‖k‖|s − t|² ,

which is `o(|s − t|)` and therefore invisible to the derivative. That is the whole of
`hasDerivAt_bareTrace_of_profileEquation`, and it costs no joint regularity theorem.

## The sign is +i, not -i

`ScatteringData.hcurrent` is spelled `∂_t ρ̂ = −i Σ_j k_j (v_j f)^_k(t,tk)`. **That sign is not
derivable, and its negation is.** The reason is a convention clash internal to the repository, not
an analytic gap, and it is recorded as `MATH-R10-continuity-sign-convention`:

* the project-wide velocity-moment naming convention is `∂_η^β a_α = i^{|β|} a_{α+β}`
  (`Limit.IsVelocityMomentFamily`, `EpsilonLimitSetup.coordDerivX_limitMomentRep`,
  `ScatteringData.hvelAll`);
* the trace line is `η = +t·k` (`Limit.bareTrace`) and the shear shifts by `η − t·ℓ`
  (`Limit.shearDot`); together these force the velocity Fourier convention `e^{−i⟪η,v⟫}`, for
  which `∂_{η_j} f̂ = −i (v_j f)^`.

The two are off by `(−1)^{|β|}`, so `a_α` is `(−1)^{|α|}` times the mixed Fourier coefficient of
`v^α f`, and the source's `−i Σ_j k_j (v_j f)^` **is** the `+i Σ_j k_j a_{e_j}` proved here. A
one-line witness that no other reading survives: take `W = 0`, so `unregProfileRhs` vanishes
identically and `â₀(t,k,η) = F(k,η)` is constant in time; then `g'(t) = k·∂_η F(k,tk)` while
`−i Σ_j k_j a_{e_j} = −k·∂_η F(k,tk)`. Only the zero family satisfies both. Consequently
`Limit.ScatteringData` **cannot be instantiated at any family that solves the `α = 0` profile
equation** until `hcurrent`'s sign is settled — that, and not any missing estimate, is what now
blocks the bundle's construction.

## Interval and regime

The **open** horizon `(0, T)`, every lattice mode, every dimension. The endpoint restriction is
inherited from `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_zero` and is the standing
`MATH-P15E-pointwise-equation-endpoints`; `ScatteringData.hdtTrace`/`hcurrent` are stated on
`[0,∞)`, which this module reaches neither at `t = 0` nor beyond `T`
(`MATH-P15E-global-pointwise-representative`).

Budget: `d < 2q` and `1 + q ≤ ⌊P.m⌋` — one order of headroom above the naming identity's trace
order, exactly what `EpsilonLimitSetup.hasFDerivAt_limitMomentRep` at `β = 0` costs. The general
statements (`unregProfileRhs_zero_onLine`, `hasDerivAt_bareTrace_of_profileEquation`,
`hasDerivAt_onLine_of_fderiv_naming`) have no budget at all: they are stated for an arbitrary
coefficient family and an arbitrary spatially homogeneous equilibrium.

## Deferred tasks

- The sign of `Limit.ScatteringData.hcurrent` is left untouched; changing it is a gate decision,
  not a formalizer's. `MATH-R10-continuity-sign-convention` carries it.
- The four `ScatteringData` fields other than `hdtTrace`/`hcurrent` that still block a bundle
  instance at the limit are unchanged (`MATH-R10-scatteringdata-untruncated-fields`,
  `MATH-R6-scatteringdata-unconstructed`), as is flag F5 (`duhamelIncrement`).

## Downstream users

None yet. The consumer these two theorems are built for is a `Limit.ScatteringData` instance at the
`ε` limit, which remains blocked on the sign decision above and on the fields the two register
entries name.
