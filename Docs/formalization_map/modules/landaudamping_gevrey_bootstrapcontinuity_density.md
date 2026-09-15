---
module_path: LandauDamping/Gevrey/BootstrapContinuity/Density.lean
import_path: LandauDamping.Gevrey.BootstrapContinuity.Density
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: cor:P14-Rho-cont
    declaration: continuousOn_Rho_eps
    status: partial
    divergence: `hmeas` and `hfin` are added hypotheses; the source derives measurability
      from a Sobolev embedding that `def:P00-Xast-quote` does not state, and finiteness
      from P13's own working hypothesis at each finite `T`, so carrying both explicitly
      is more honest and costs the caller exactly what P13 already supplies.
  - label: lem:P14-integral-cont
    declaration: continuousOn_Rho_eps
    status: partial
    divergence: the source's standalone continuity lemma for an indefinite Lebesgue
      integral is not restated here -- it is Mathlib's
      `intervalIntegral.continuousOn_primitive`, applied inside `continuousOn_Rho_eps`,
      so the label is claimed only through its one consumer and only on the windows
      `[0, T0+1]` that consumer needs. The added `hmeas` and `hfin` are as in the
      `cor:P14-Rho-cont` row.
  - label: def:P14-quantities
    declaration: monotoneOn_Rho_eps
    status: partial
    divergence: added `hfin`, because `ENNReal.toReal` is not monotone across `⊤`.
tags:
  - bootstrap-quantities
  - continuity
  - density
  - coefficient-side
  - landau-damping
---

# Continuity and monotonicity of `Rho_ε`

P14 Part 4, density side: `T ↦ Rho_ε(T)` is continuous and nondecreasing on `[0, ∞)`. These are
the two facts the clopen bootstrap argument of `sec:P14-closure` needs of the density quantity —
continuity so that the admissible set is closed, monotonicity so that the horizon can be advanced.

## Main definitions

- `rhoIntegrand` — the `ℝ≥0∞` time-density `h(t) = ⟨t⟩^{2b} Σ_{k ≠ 0} A(t;k,k·t)² ‖ρ̂_ε(t,k)‖²`
  that `Rho_ε` integrates, named so the two side hypotheses can be stated about it.

## Main theorems

- `Rho_eps_eq_sqrt_lintegral_rhoIntegrand` — `Rho_ε` in terms of the named density; `rfl`.
- `integrableOn_rhoIntegrand_toReal` — the `toReal` density is integrable on `(0,T]` under `hfin`.
- `Rho_eps_eq_sqrt_integral` — the `ℝ≥0∞`-to-Bochner passage: `Rho_ε(T) = √(∫_{(0,T]} h.toReal)`.
- `continuousOn_Rho_eps` — `cor:P14-Rho-cont`, with `lem:P14-integral-cont` supplied by Mathlib.
- `monotoneOn_Rho_eps` — the nondecreasing clause of `def:P14-quantities`, density side.

## Mathematical role

`Rho_ε(T) = √((∫⁻_{(0,T]} h)ᵀᵒᴿᵉᵃˡ)` is a square root of an *indefinite integral*, so continuity
in the horizon is absolute continuity of the Lebesgue integral with respect to the measure of its
domain of integration — a statement about the window, not about the integrand. Given
measurability and local finiteness of `h` the whole of `cor:P14-Rho-cont` is therefore
`intervalIntegral.continuousOn_primitive`, which is already in Mathlib and is stated for exactly
the half-open window `Set.Ioc 0 T` that `Rho_eps` uses; no `Ioc`/`Icc` conversion, and no
continuity or extra integrability of `h` itself, is needed. `lem:P14-integral-cont` is therefore
not re-proved.

The `ℝ≥0∞`-to-Bochner passage is `MeasureTheory.integral_toReal`, whose a.e.-finiteness side
condition is exactly `hfin` at the horizon in question. Monotonicity is `lintegral_mono_set` on
nested windows followed by `ENNReal.toReal_mono` — and that last step is the whole reason `hfin`
appears in `monotoneOn_Rho_eps`: `toReal` sends `⊤` to `0`, so without finiteness at the *larger*
horizon the inequality can fail.

## Why this half of P14 needs no `X_*` bridge

This module imports nothing from `RegularizedVP` and nothing from the packet's `X_*` bridge, and
it must stay that way. The packet's finding (III) is precisely that `Rho_ε` continuity is free:
the abstract coefficient family `rhohat` never has to be identified with a curve in a normed
space, because the horizon variable enters only through the domain of integration. The energy
side (`BootstrapContinuity/Energy.lean`) is the opposite case, and keeping the two in separate
modules is what makes the contrast checkable rather than asserted.

## Why the page is `partial`

Both headline theorems take `hmeas` and `hfin` as arguments, and no declaration in this
repository constructs a concrete `rhohat` that discharges them — `rhohat` is an abstract input
throughout `BootstrapQuantities`. The source derives both (measurability from a Sobolev embedding
that `def:P00-Xast-quote` does not actually state, finiteness from P13's working hypothesis at
each finite `T`), so they are honest hypotheses rather than gaps in the mathematics; but by the
`check_page_status.py` criterion an undischarged hypothesis makes the module's content
conditional, and the page status records that.

## Downstream users

The closure argument of `sec:P14-closure` (`Gevrey/GlobalClosure.lean`): continuity feeds the
closedness half of the clopen argument and monotonicity the advancing half.

## Deferred tasks

- Discharging `hmeas`/`hfin` needs a concrete `rhohat`, which is register entry `D-4`'s function
  space question on the density side. Nothing in Part 4 owes mathematics for it.
