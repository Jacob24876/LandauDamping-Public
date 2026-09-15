---
module_path: LandauDamping/Gevrey/Background/Estimate.lean
import_path: LandauDamping.Gevrey.Background.Estimate
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: eq:P07-Cstar
    declaration: Cstar
    status: proved
    divergence: a `def` whose arguments are the Sobolev order, the potential constant, the
      dimension, the moment order and the equilibrium quantity, and **nothing else**, so it is bound
      outside every time, multi-index, frequency, density, regularization parameter and solution --
      `rem:P07-quantifiers`' order is structural in the signature, not a comment.
  - label: eq:P07-step2
    declaration: weight_mul_norm_background_le
    status: proved
    divergence: proved for **every** lattice point including zero, where the left side vanishes
      because the field symbol carries the factor of the lattice norm; the source states the step on
      the punctured lattice.
  - label: eq:P07-shear
    declaration: lintegral_velocity_shift_eq_thetaAlphaSq
    status: proved
    divergence: stated for an arbitrary shift vector, of which the source's free-transport shift is
      an instance, and between measure-theoretic integrals, so no integrability hypothesis is
      needed.
  - label: eq:P07-step3
    declaration: weightedCoeffSq_background_le_ofReal
    status: proved
    divergence: stated on the measure-theoretic layer, i.e. as a bound on the weighted coefficient
      functional by the square of the source's right-hand side, because the finiteness it carries is
      exactly what the `L2` membership clause needs and a real-valued square-root statement would
      discard it.
  - label: eq:P07-Psi-norm
    declaration: weightedCoeffSq_background_le
    status: proved
    divergence: the real-valued form of the previous row, which is `eq:P07-Psi-norm` on the nose
      with the constant of `eq:P07-Cstar` verbatim.
  - label: prop:P07-bg-quantified
    declaration: background_memLp
    status: partial
    divergence: only the clause asserting that the velocity-weighted background forcing lies in
      `L2`, and it adds measurability of the coefficient field, which is the source's own Step 1
      remark that the object is measurable on the mixed frequency space.
tags:
  - landau-damping
  - gevrey
  - energy-estimate
  - background-forcing
  - translation-invariance
  - explicit-constant
  - asymptotics
---

# P07 slice 5 -- Steps 2 and 3, and the constant

`sec:P07-proof` Steps 2 and 3: the pointwise majorization `eq:P07-step2`, translation invariance
`eq:P07-shear`, and the resulting bound `eq:P07-step3` / `eq:P07-Psi-norm`.

## Main definitions

- `Cstar` -- `eq:P07-Cstar`, the explicit constant. Bound outside every time, multi-index, frequency, density, regularization parameter and solution.

## Main theorems

- `Cstar_nonneg` -- nonnegativity, for nonnegative potential constant and equilibrium quantity.
- `rpow_two_succ_mul_sqrt_two` -- the arithmetic behind the last line of `eq:P07-step2`: `lem:P07-split`'s constant times `lem:P07-field-density`'s is `eq:P07-Cstar`'s.
- `weight_mul_norm_background_le` -- **`eq:P07-step2`**, the pointwise majorization, for every lattice point.
- `lintegral_velocity_shift_eq_thetaAlphaSq` -- **`eq:P07-shear`**: the velocity integral is invariant under the free-transport shift, hence **independent of the lattice point**.
- `weightedCoeffSq_background_le_ofReal` -- **`eq:P07-step3`** on the measure-theoretic layer.
- `weightedCoeffSq_background_le` -- **`eq:P07-Psi-norm`**, the real-valued form.
- `background_memLp` -- the `L2` membership clause of `prop:P07-bg-quantified`.

## Mathematical role

Step 3, not Cauchy-Schwarz, is where the density norm is created: for each fixed lattice point the
velocity-frequency shift is a translation and Lebesgue measure is translation invariant, so the
velocity integral is independent of the lattice point and factors out of the sum. Without the change
of variables the integral would still depend on the lattice point -- correction (C4) of the source,
and the reason `lem:P07-split`'s residual factor has to be free of it.

**Ordering.** The `L2` membership is *proved from* the Steps 2-3 bound; Plancherel is not invoked
in this module at all. That is the ordering warning of the packet's formalization target, obeyed.

## Downstream users

`Gevrey/Background/Estimate/Pairing.lean` (Steps 4 and 5, `cor:P07-P09`, `rem:P07-realpart`) and
`Gevrey/Background/Estimate/Physical.lean`.

## Compatibility notes

**The hypothesis block** is the sub-list `ass:P07-params` and nothing more: nonnegative Sobolev
order, Gevrey exponent in the half-open unit interval, positive Gevrey radius below its ceiling, and
nonnegative time. The radius enters **only** through the single inequality bounding it by the
ceiling -- audit item (A3) -- so the statements are *more general* than `ass:P07-params`, which
additionally fixes the radius's closed form; the decay exponent, the drop and the limiting radius
never appear. A caller holding an `LDParameters` gets the whole block free from `sigma_nonneg`,
`s_pos`, `s_le_one`, `lam_pos` and `lam_lt_lam1`.

The hypothesis on the Gevrey quantity is stated on the measure-theoretic layer of
`Gevrey/Background/Equilibrium.lean` rather than on its real square root. That is **not** a
presentational choice: the real quantity is zero when the integral diverges, so a real-valued
hypothesis would be satisfied vacuously by a divergent profile and the conclusion would then be
false. The blueprint's signature for item 17 stated it on the real layer; this module states it on
the honest one.

## Deferred tasks

- **`MATH-P07-F3`.** `ass:P07-R` is taken as a hypothesis, in the style register entry `D-4` covers,
  and **no item here discharges `D-4`**: the conclusion's two factors enter as abstract coefficient
  fields plus finiteness, the same abstraction `Ener_eps`/`Rho_eps` already use. `rem:P07-R-is-rhs`
  is explicit that the assumption is only finiteness of the conclusion's own right-hand side, so
  this is faithful rather than a weakening -- but `D-4` is untouched by this work.
- No `sorry`/`admit`/`axiom`.
