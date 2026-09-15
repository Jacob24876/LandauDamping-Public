---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/LimitEquation.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.LimitEquation
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - velocity-moments
  - gevrey
  - bounds
---

# The four `ε`-limit inputs of the per-moment equation

## Main definitions

- `limitFieldProfile` — the lattice profile the bare field coefficient is dominated by, at the horizon-uniform Gevrey rate.
- `limitFieldMass` — the horizon-uniform `ℓ¹` mass of the bare field coefficient of the `ε` limit.

## Main theorems

- `gevreyMomentSupConst_le_zero` — the Gevrey sup amplitude at a retained moment is largest at the initial time; `Uniform.lean`'s `gevreySupConst_le_zero` at a general trace order.
- `EpsilonLimitSetup.norm_limitMomentRep_le_horizon` — **a single sup bound for every retained limiting moment, on the whole horizon**: the Gevrey bound with the exponential discarded and the amplitude read at `t = 0`.
- `limitFieldProfile_nonneg`, `summable_limitFieldProfile` — the profile is nonnegative and summable.
- `limitFieldMass_nonneg` — the mass is nonnegative.
- `EpsilonLimitSetup.norm_bareFieldCoeff_limitCoeffRep_le_profile` — the bare field coefficient is dominated by the profile, with a `t`-free right-hand side.
- `EpsilonLimitSetup.summable_bareFieldCoeff_limitCoeffRep` — hence the `j`-summed field coefficient is `ℓ¹` on the lattice, at every horizon time.
- `EpsilonLimitSetup.tsum_bareFieldCoeff_limitCoeffRep_le` — with `limitFieldMass` as a horizon-uniform bound for its mass.
- `EpsilonLimitSetup.hasDerivAt_limitMomentRep_line` — **the naming identity restricted to a velocity coordinate line**: `Naming.lean`'s Fréchet statement on the sup-normed carrier, transported through the re-norming.
- `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_zero` — the `α = 0` equation, read at `limitMomentRep 0` with the right-hand side spelled as `unregProfileRhs` of the moment family.

## Mathematical role

`HkmClass/EquationDeriv.lean` reduces R9 item (c) to five inputs. Four of them are assembled here
from statements already in the tree: the `α = 0` equation
(`EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep`, transported by `limitMomentRep_zero`), the
naming identity (`hasFDerivAt_limitMomentRep`, restricted to a line), a sup bound on the retained
moments (`norm_limitMomentRep_gevrey_le` with the exponential discarded and the amplitude read at
the initial time), and the field's `ℓ¹` mass on the lattice
(`norm_bareFieldCoeff_le_of_gevrey` at the horizon-uniform Gevrey pair, against
`summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`).

The **fifth** input is not in the tree and is carried as a hypothesis by the consumer: the
equilibrium's *higher* velocity moments. `Limit.EquilibriumClass` controls `f̂⁰` and its first
derivative only (`hf0dec`, `hG0bd`), and `ass:P07-f0` (`hf0vel`) is a naming identity that supplies
neither differentiability nor a size bound at order `≥ 2`. Every term of `eq:unreg-profile` at
index `γ` reads `(∇_v f̂⁰)_γ`, so the equation at `γ ≠ 0` cannot be stated, let alone proved,
without them. See `MATH-R9-equilibrium-higher-moments`.

The carrier seam is worth naming: `hasFDerivAt_limitMomentRep` is a Fréchet statement on the
sup-normed `X d`, and every consumer needs a one-dimensional derivative along
`r ↦ η + r·e_i` in the Euclidean fibre. The two carriers are the same vector space with two norms,
so the transport is the chain rule through the re-norming and costs nothing —
`xToEuclidean (ζ + r • Pi.single i 1) = xToEuclidean ζ + r • EuclideanSpace.single i 1` holds by
`rfl`.

## Downstream users

`HkmClass/MomentEquation.lean`.

## Compatibility notes

`gevreyMomentSupConst_le_zero` is the general-trace-order analogue of `Uniform.lean`'s
`gevreySupConst_le_zero`; the two are deliberately separate because `gevreySupConst` is
`gevreyMomentSupConst` at `q = ⌊P.m⌋` and the shorter form is what the `β = 0` consumers hold.

## Deferred tasks

The `ℓ¹` mass `limitFieldMass` is a horizon-uniform bound, not a sharp one: the exponential is
discarded at the on-line point through `latticeBracket_le_mixedBracket_onLine`, which is all the
Taylor step needs. A sharper mass would only matter for a decay statement, which this packet does
not make.
