---
module_path: LandauDamping/Limit/GlobalData/EnerBudget.lean
import_path: LandauDamping.Limit.GlobalData.EnerBudget
namespace: LandauDamping
dependency_layer: Asymptotics
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: thm:P14-main
    declaration: exists_regProfileSolution_enerBudget_of_classes
    status: partial
    divergence: "Only the ENERGY clause of the three the label states, and read at a single time
      `t` in `[0,T]` through the running supremum rather than at the horizon: the label's
      `Ener_eps(T) <= 2 K_E eps0` is a bound on an `sSup`, and turning it into a per-time bound
      needs the `BddAbove` witness `GlobalData.bddAbove_enerFun`. Everything
      `Limit.global_bound_of_classes` discloses travels here unchanged -- the bounds hold at a
      solution of the REGULARIZED profile equation whose construction inherits
      `Limit.barrier_regProfileHi`'s five disclosed departures (the pointwise-envelope carrier
      `Limit.EnvBound` in place of `X_*` with a horizon-graded constant, the two-sided window where
      the source states `[0,T]`, `MATH-P08-Wreal`'s three conjugate symmetries plus the datum's
      `L^2` size, `(d : R) < q_0`, and the order-`0` `max 1` clamp) together with
      `Limit.GevData`'s mode-uniform datum half and `Limit.EquilibriumClass.hstar`'s weak-coupling
      threshold. Equilibrium fibrewise moment measurability remains explicit; forcing
      measurability and forcing-pairing integrability are derived at the constructed solution.
      One narrowing is this module's own and is a strengthening in
      the useful direction: the reaction constant `C_HL` is bound OUTSIDE the scale quantifier, via
      `global_bound_uniform` rather than `global_bound`, so the smallness threshold `eps_*` is one
      threshold rather than a family of them."
tags:
  - landau-damping
  - p23
  - global-data
  - bootstrap
  - epsilon-limit
  - energy
---

# `LandauDamping/Limit/GlobalData/EnerBudget.lean`

## Main theorems

- `enerFun_le_of_Ener_eps_le` — `Ener_ε(T) ≤ B` bounds the energy functional at every `t ∈ [0,T]`, given an explicit `BddAbove` witness.
- `enerSum_le_of_globalData` — the same at a `LandauDamping.GlobalData`, where the witness is a theorem (`GlobalData.bddAbove_enerFun`) rather than an assumption.
- `exists_regProfileSolution_enerBudget_of_classes` — the ε-free per-time energy budget at the constructed solution, with `C_HL` bound before the scale.

## Mathematical role

`_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-uniform-regclass` calls its obstruction (1)
*epsilon-uniformity*: the construction's own a-priori control is `Limit.barrierHi`, whose rate
carries `ε⁻¹` and whose value therefore grows like `e^{C/ε}`, so no single `M` comes from that
route; the ε-free budget is P14's `Ener_ε ≤ 2K_Eε₀`. This module makes that sentence usable, and
correction (5′) of the entry named exactly the two things that had to be arranged.

**`C_HL` before `ε`.** `Limit.global_bound_of_classes` runs `LandauDamping.global_bound` at the
bundle it has just built, so its reaction constant — and hence its threshold `ε_*` — depends on that
bundle, i.e. on `ε`. A family of thresholds is no threshold. `LandauDamping.global_bound_uniform`
binds `C_HL` before the bundle (P15 gate G-1, branch (a)), so running *it* puts `∃ C_HL` outside
`∀ ε`.

**The running supremum.** `Ener_ε` is `sSup (𝖤 '' [0,T])`, and Mathlib's real `sSup` is `0` on an
unbounded set — so `Ener_ε(T) ≤ B` carries no information about a single time without a `BddAbove`
witness. `LandauDamping.GlobalData.bddAbove_enerFun` supplies it from continuity of `𝖤` on `[0,∞)`
and compactness of `[0,T]`.

Every argument of the resulting constant `K_E = KEnerAt d P C_* C_{b,1} κ₀ γ_res` is built from
`(d, P, C_W, γ_W, f⁰)` alone. **`ε` occurs in none of them.**

## Downstream users

`Limit/RegLicence/Numerical.lean`, which runs this at `Limit.extraMomentParameters P` and reads off
the numerical fields of `Limit.RegClassResidual`.

## Compatibility notes

`Limit.exists_globalData_of_classes` grew a seventh conclusion for this module — the
`Limit.RegProfileSolution` the bundle was assembled at, together with
`G.fcoeff = fun t α => mixedCoeffUncurry (S.a t α)`, the order-`0` reflection symmetry, the Gevrey
finiteness of every retained moment at the **running** radius `lam P t`, and the two structural
clauses `Limit.regClass_of_globalData` spends (smooth order-`0` fibres, full velocity-moment
naming). Its proof already bound every component; this is the one-clause change correction (5″) of
the register entry asked for. `GlobalDataEner.hfin` was not enough on its own: it is stated at the
frozen radius `lam P 0`, which is the wrong one for `Limit.sobolevNormQ_le_gevreyNormB`.

## Deferred tasks

`MATH-R8-epsilonlimitsetup-uniform-regclass` remains narrowed, not closed; equilibrium fibre
measurability remains explicit.

## Compatibility notes (R10, 2026-09-10)

One conclusion was added to the existential(s) here by the R10 global/public assembly packet:
the horizon-uniform Gevrey envelope of the constructed profile **and of its right-hand side**,
in the shape `Limit.gevWindowRhs_of_solution` returns. It was available all along —
`Limit.exists_regProfileSolution_globalData13_unconditional`'s `EnvBound` and radius-free
`GevBound` clauses are bound in `Limit.exists_globalData_of_classes`'s own proof and were
consumed and dropped — and it is threaded outward here so that
`Limit.exists_regClassFamily_uniform_of_classes` can export it. Its consumer is
`Limit.regEnergyInput_of_gevWindowRhs`, which is what makes the pair energy input derivable at
the padded scale family of `Limit/EpsilonLimit/ZeroPad.lean`. No hypothesis changed and no other
conclusion changed.
