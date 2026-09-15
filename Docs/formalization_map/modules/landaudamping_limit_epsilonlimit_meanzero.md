---
module_path: LandauDamping/Limit/EpsilonLimit/MeanZero.lean
import_path: LandauDamping.Limit.EpsilonLimit.MeanZero
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - conservation
  - mean-zero
  - total-mass
---

# Conservation of the total perturbation mass, at the coefficient level

## Main theorems

- `bareFieldCoeff_zero_apply` — the bare field has no zero spatial mode, componentwise: the symbol carries the factor `k_j`, which is `0` at `k = 0`, with no hypothesis on the coefficient field.
- `shearDot_bareFieldCoeff_gradVCoeff_zeroMode` — the background shear of a bare field against the velocity gradient of a **spatially homogeneous** equilibrium vanishes at the zero spatial mode, at **every** velocity frequency: homogeneity collapses the internal mode sum onto `l = k`, and at `k = 0` that single term carries the vanishing field.
- `shearDot_dtMul_totalMass` — the shear of an **arbitrary** field against the streaming bracket `𝒟ₜ g` vanishes at the total mass mode `(k, η) = (0, 0)`, by the shear invariance of the streaming symbol (`Nonlinear.dtSymbol_shift`, `lem:P15a-divfree`): the symbol at the shifted frequency is `i(η − t·k)_j`, which is `0` at `(0,0)` independently of the summation index, so every summand vanishes and no summability is needed.
- `unregProfileRhs_totalMass`, `unregProfileRhs_apply_totalMass` — the whole right-hand side of `eq:unreg-profile` at the zeroth velocity moment vanishes at the total mass mode, for every kernel, time and coefficient family, given only spatial homogeneity of the equilibrium.
- `EpsilonLimitSetup.hasDerivAt_limitCoeffRep_totalMass`, `EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep_totalMass` — at the total mass mode the canonical pointwise representative has derivative `0` at every interior horizon time; the second discharges the equilibrium sup bound from `EquilibriumClass`.
- `EpsilonLimitSetup.limitCoeffRep_eq_initial_of_hasDerivAt_zero` — constancy from a zero derivative **through the `t = 0` boundary**: a coefficient with zero derivative on the open horizon is constant on the closed horizon. Mathlib's `constant_of_has_deriv_right_zero` is applied on `[c, T]` for every `c > 0`, and the initial time is reached by continuity of the representative along `𝓝[Ioi 0] 0`; the degenerate horizon `T = 0` needs no hypothesis.
- `EpsilonLimitSetup.limitCoeffRep_totalMass_eq_initial`, `EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_initial` — **conservation on a fixed horizon**: the total mass mode has the same value at every horizon time as at the initial time. Unconditional on the datum.
- `EpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit` — the initial-datum bridge: the representative's `t = 0` value is a prescribed constant exactly when the regularized data agree at that mode, since the limit of an eventually-constant family is that constant.
- `EpsilonLimitSetup.limitCoeffRep_totalMass_eq_zero`, `EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_zero`, `EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_zero_of_datum` — **the deliverable**: a datum whose total mass mode vanishes keeps it vanishing at every horizon time. The third takes the hypothesis in the shape an initial-datum family produces (`∀ eps > 0, S eps .a 0 0 = f_in 0` together with `f_in 0 0 0 = 0`).
- `GlobalFiniteMomentGevreyLimit.limitCoeffRep_totalMass_eq_initial_horizonCeil`, `GlobalFiniteMomentGevreyLimit.limitCoeffRep_totalMass_eq_zero_horizonCeil` — the same two statements on the global horizon family, at the representative belonging to the horizon `⌈t⌉ + 1`, at every nonnegative time. No equilibrium sup bound is needed: the derivative is read off the record field.
- `GlobalFiniteMomentGevreyLimit.scatteringTotalMass_eq_zero` — the transfer as far as the tree allows: any `t → ∞` limit of the conserved total mass mode is `0`.

## Mathematical role

`cleanLD.tex`'s `thm:MV` hypothesizes `∫_{𝕋^d×ℝ^d} h_in = 0`. In mixed Fourier coordinates that
integral is the single coefficient at `(k, η) = (0, 0)` — the **total mass mode**. This module
proves that mode is conserved by the `ε`-limit's pointwise equation, and hence that the mean-zero
hypothesis propagates.

**Two statements, deliberately kept apart.** Constancy in time at the total mass mode is
*unconditional* — no hypothesis on the initial datum enters — and is the coefficient form of
conservation of total mass. Vanishing is *conditional* on mean-zero, at that single mode only.
Nothing here asserts that `limitCoeffRep t 0 η = 0` for `η ≠ 0`; that statement is false, and the
next section says why even *constancy* fails there.

## Compatibility notes

**The mode is `(0,0)`, not `k = 0` at every `η` — a correction to the executed blueprint.**
`_formalization/r5_mean_zero.blueprint.md`'s math-check asserts that at `k = 0` the whole
right-hand side vanishes "for every `η`, not just `η = 0`", on the strength of the multiplier `k_j`
in `bareFieldCoeff`. That is true of one summand and **false of the other**, because
`shearDot t E u k η = ∑_l ∑_j E(l)_j u_j(k − l, η − t·l)` evaluates the field at the *internal* mode
`l`, not at the outer mode `k`, so `bareFieldCoeff W b t 0 = 0` alone kills nothing:

- the **background** summand dies because `f̂⁰` is spatially homogeneous, which collapses the mode
  sum onto `l = k`, and at `k = 0` that surviving term carries `E(0)_j = 0`. This does hold at
  every `η`;
- the **quadratic** summand dies only because the streaming symbol `i(η − t·k)_j` vanishes at
  `(0,0)`. At `k = 0` and `η ≠ 0` that symbol is `i η_j ≠ 0` and there is no cancellation, so
  `∂_t â₀(t, 0, η)` genuinely need not vanish.

So blueprint items 3–7, stated there as "`∀ η`", are proved here at `η = 0` only. That is not a
weakening relative to the source: `thm:MV`'s mean-zero hypothesis constrains exactly the `(0,0)`
coefficient, and the risk ledger's own warning (do not prove `a(t,0,η) = 0` for every `η`) is about
the same distinction from the other side.

**No `alignment:` row for `thm:MV`.** `cleanLD.tex` sits untracked at the repository root and is
not a registered slug in `sources.txt`, so a row citing `thm:MV` would vendor a label snapshot
against a file no revision stores — the exact provenance defect `scripts/check_labels.py` exists to
catch. The correspondence is therefore recorded in prose here and in the module docstring, and the
page's `source:` names the packet the module lives in.

**Physical-to-coefficient translation is out of scope.** `thm:MV`'s hypothesis integrates a
physical-space function, and no physical-space `h_in` object exists in the tree: `InitialClass`
carries the Fourier-side family `f_in : (Fin d → ℕ) → MixedCoeffField d d` directly. The mean-zero
hypothesis therefore enters here as a coefficient identity. Register entry `MATH-MAIN-mean-zero`,
narrowed to that translation.

**The initial-datum pinning is a hypothesis, not a theorem.** `EpsilonLimitSetup`'s only
initial-time field is `hdata`, the statement that the `t = 0` carrier distances are Cauchy along the
positive-scale filter; there is **no** field pinning the regularized family's datum to an
`InitialClass`. So `limitCoeffRep_zero_eq_of_regInit` takes the pinning as an argument, and every
vanishing statement inherits it. This is the one place the blueprint was underspecified (its risk
ledger item 2) and the finding is that the path does not exist yet, not that it was routed around.
Register entry `MATH-R5-regularized-initial-datum`.

**The interval, and the `t = 0` boundary.** The derivative is available on the open horizon only
(`MATH-P15E-pointwise-equation-endpoints`); the closed-horizon constancy statements reach `t = 0` by
continuity of the representative, never by a derivative there.

**Per-horizon, not one global representative.** The global statements are at the representative
belonging to the horizon `⌈t⌉ + 1`, exactly as
`GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil` is, and for the same reason
(`MATH-P15E-global-pointwise-representative`).

**The scattering profile's total mass mode is not reachable.** Blueprint item 9 asks for
`finf 0 (0,0) = 0` at `Limit.scattering`'s profile. Two independent obstructions: `finf α` is a
`coeFn` representative of a limit in `Lp ℂ 2 (coeffMeasure d d)`, and `coeffMeasure d d` is
counting-measure ⊗ Lebesgue, so the single index `(0,0)` is a **null set** — no pointwise value
there is determined by the `L²` class, and a different representative of the same limit takes a
different value; and `Limit.ScatteringData.f` is an independent hypothesis bundle that nothing yet
identifies with `limitCoeffRep`. `scatteringTotalMass_eq_zero` states what does transfer, so that a
future pointwise scattering profile inherits the conclusion by instantiation. Register entry
`MATH-R5-scattering-total-mass`.

## Downstream users

The main-theorem repair line: the mean-zero clause of the headline, once the public-datum compiler
supplies the physical-to-coefficient translation and the constructed solution is pinned to a datum.

## Deferred tasks

- `MATH-MAIN-mean-zero` — **narrowed** to the physical-to-coefficient half: translating
  `∫ h_in = 0` into the coefficient identity at `(k,η) = (0,0)`, which needs a physical-space datum
  object that does not exist yet.
- `MATH-R5-regularized-initial-datum` — pin the regularized scale family's `t = 0` datum to an
  `InitialClass`, discharging the `hinit`/`hpin` hypotheses.
- `MATH-R5-scattering-total-mass` — the total mass mode of an actual scattering profile, which needs
  a pointwise scattering representative.
- `MATH-P15E-pointwise-equation-endpoints`, `MATH-P15E-global-pointwise-representative` — inherited
  unchanged from the pointwise equation this module consumes.
