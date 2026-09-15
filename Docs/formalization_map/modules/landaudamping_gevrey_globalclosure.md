---
module_path: LandauDamping/Gevrey/GlobalClosure.lean
import_path: LandauDamping.Gevrey.GlobalClosure
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: def:P14-admissible
    declaration: Admissible
    status: proved
    divergence: stated over the abstract coefficient families `rhohat`/`fcoeff`
      directly rather than over the packet's `GlobalData` bundle, which is strictly more
      general and is what the bundle-level closure instantiates; the predicate itself is
      the source's, constant for constant.
  - label: lem:P14-interval
    declaration: admissible_downward
    status: partial
    divergence: the two monotonicity facts are carried as hypotheses rather than
      derived in place, and the source's trichotomy `I = [0,∞) | [0,T*) | [0,T*]` is
      not stated at all — the closure this packet uses is the landed clopen argument,
      which never needs it (`rem:P14-clopen-equiv`).
  - label: lem:P14-nonempty
    declaration: zero_admissible
    status: partial
    divergence: the identification `f_ε(0) = f_{ε,in}` is the landed `initial_bounds_at`'
      added hypothesis `hinit` (register entry `D-4`) rather than a definitional
      identity, so the statement is conditional on it.
  - label: thm:P14-main
    declaration: KEner
    status: proved
    divergence: the energy bootstrap constant of P09's `eq:P09-KE`, transcribed from
      `energy_improvement`'s `hKEchoice` shape with equality rather than as an
      inequality constraint.
  - label: thm:P14-main
    declaration: epsStar
    status: proved
    divergence: the three thresholds are transcribed from the landed signatures of
      `energy_improvement`, `absorption_of_bootstrap` and `density_improvement_toReal`
      rather than from the source's displays; the constants they name are carried as
      free real arguments because `LDParameters` holds none of them.
  - label: thm:P14-main
    declaration: Cdiss
    status: proved
    divergence: the source's displayed closed form verbatim, whose `32`/`128` are the
      `4K` ceiling-substituted constants while its own proof paragraph substitutes the
      improved `2K` bounds (which would give `16`/`32`); a larger constant is still an
      upper bound.
tags:
  - bootstrap
  - closure
  - constants
  - landau-damping
---

# Admissibility and the headline constants of `thm:P14-main`

The two-constant bootstrap set of `def:P14-admissible`, its downward closure and nonemptiness
(`lem:P14-interval`, `lem:P14-nonempty`), and the four closed-form constants the headline theorem
quantifies over.

## Two constants, not one

`Admissible` is **not** P01's `def:P01-bootstrap-interval`, which shares a single `K` between the
density and energy clauses. P09's `prop:P09-singleK` proves that one `K` cannot be handed both to
the energy hypothesis and to the density conclusion once P09 is in the loop, so
`def:P14-admissible` restates admissibility with separate `K_ρ` and `K_E`. This module restates it
**locally** rather than editing P01's own predicate, so register entry `DEC-P09-twoK` is *not*
fired by this packet.

## Why these are stated over `fcoeff`/`rhohat` rather than over `GlobalData`

The P14 blueprint states these three declarations against its `GlobalData` structure (item 33).
When they landed, that structure was blocked on the `DEC-10` Slice B prerequisite packet — gate
G-E had found that at the then-landed Gevrey radius one of its fields is false at `t = 0`, so the
bundle was not known to be inhabited. Slice B has since landed and `GlobalData` exists
(`GlobalClosure/Data.lean`), but the shape here is kept: taking the two coefficient families
directly is strictly more general, and every field of `GlobalData` these three would have read is
either `fcoeff`, `rhohat`, or one of the monotonicity/initial-data facts carried explicitly. The
bundle-level closure `global_closure` instantiates them, which is the check that the generality
costs nothing.

## The constants are transcribed from the landed signatures, not from the tex

`KEner` matches `EnergyBootstrap.energy_improvement`'s `hKEchoice` shape, so the headline theorem
instantiates it by `le_rfl`. `epsStar`'s three terms are, in order, the `heps2` of
`energy_improvement` (P09 `eq:P09-eps2`), the `heps1` of `absorption_of_bootstrap` (P09
`eq:P09-eps1`), and the smallness hypothesis of `Density.density_improvement_toReal` (P13
`eq:P13-eps0`).

**The `CHL` argument of `epsStar` is legitimate only because of this packet's repair R1.** After
that repair `Density.assembly_flat_of_P12` produces `C_HL` before any `ε₀` is named, so `epsStar`
may precede `eps0` in the quantifier ledger of `rem:P14-quantifiers`. Before the repair the landed
order made this impossible — that is the whole content of register entry
`HYG-P12-eps0-before-CHL`.

## Main definitions

- `Admissible` — `Rho_ε(T) ≤ 4K_ρε₀ ∧ Ener_ε(T) ≤ 4K_Eε₀`, with separate constants.
- `KEner` — `K_E = √N_m + 8 N_m C_* C_{b,1} K_ρ` (P09 `eq:P09-KE`).
- `epsStar` — the smallness threshold `ε_*`, the minimum of the three landed thresholds.
- `Cdiss` — `√(1 + 32 C_* C_{b,1} K_ρ K_E + 128 C_♯ C_{b,2} K_ρ K_E² ε_A)`.

## Main theorems

- `admissible_downward` — admissibility at `T` gives it at every `T' ∈ [0,T]`, from monotonicity
  of both bootstrap quantities on `[0,∞)`.
- `zero_admissible` — the initial time is admissible, from `initial_bounds_at`, for any
  `SmallDataAt P mu` radius satisfying `lam P 0 ≤ mu`.
- `one_le_KEner` — `1 ≤ K_E`, the normalization the closure needs.
- `epsStar_pos` — `0 < ε_*`.
- `Cdiss_nonneg`, `one_le_Cdiss` — the positivity companions of `Cdiss`.

## Regime

`Admissible` carries no positivity of its own; the constants' hypotheses live at the use sites.
`epsStar_pos` takes each named denominator's strict positivity as an explicit hypothesis, because
`LDParameters` carries none of `N_m, C_*, C_♯, C_flat, C_{b,1}, C_{b,2}, c_λ, C_T, C_res, C_nl,
C_HL` and several are known only nonnegative at their landed sites. The one factor not
hypothesised is `λ(0) > 0`, from `lamInf_pos` and `lamInf_lt_lam`.

## Downstream users

`GlobalClosure/Main.lean`: `global_closure` (which consumes `Admissible` through
`bootstrap_closure_two`'s two improvement hypotheses), `diss_bound`, `global_bound`,
`global_bound_horizonSup` and `global_bound_verbatim`. `KEner` and `epsStar` are instantiated
there as `KEnerAt` and `epsStarAt`, at the packet's own arguments.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The page is `partial` because `zero_admissible` inherits `initial_bounds_at`'s `hinit` (`D-4`) and
  `admissible_downward` carries its two monotonicity facts as hypotheses. Both are discharged by
  `monotoneOn_Rho_eps` / `monotoneOn_Ener_eps` and by whatever fixes the `f_ε` function space.
- The closure and headline items (blueprint 40, 48–51) landed 2026-08-16 in
  `GlobalClosure/Main.lean` rather than here, so that this page stays the constants-and-predicate
  layer; their `alignment:` rows are on `landaudamping_gevrey_globalclosure_main`.
