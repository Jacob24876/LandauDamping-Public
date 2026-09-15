---
module_path: LandauDamping/Limit/Smoothing.lean
import_path: LandauDamping.Limit.Smoothing
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-Smap
    declaration: sobolevNormQ_dtMoment_sepsMoment_le
    status: partial
    divergence: "The `D_t S_eps` half of the label at ONE moment index and one component, on the
      coefficient carrier rather than the source's `X_*`, and as an explicit TWO-TERM price
      `(1+|t|)(C_1(eps) + Gamma) sum_g ||b|| + a_j Gamma sum_g ||b||` where the source states a
      single unspecified `C_{eps,T}||h||_{X_*}`. The second summand is the Leibniz remainder at one
      lower moment, which the source's `X_*` norm absorbs into its own sum. A finiteness conjunct
      and an a.e.-strong measurability hypothesis are added beyond the blueprint's display, for the
      reasons recorded on `Limit.sobolevNormQ_sepsMoment_le`."
  - label: lem:P00-Smap
    declaration: xlowNorm_dtMoment_sepsMoment_le
    status: partial
    divergence: "The `D_t S_eps` half at arbitrary velocity-moment budget, on the coefficient
      carrier's `X_low` rather than the source's `X_*`. The constant carries the factor `1+|t|` that
      the source hides inside a horizon-fixed `C_{eps,T}`, and the multi-index count `N_m` inherited
      from `Limit.xlowNorm_sepsMoment_le` (`MATH-P18-xlow-cardinality`) beyond the blueprint's
      displayed `uniqMomentCount`."
  - label: lem:P00-Smap
    declaration: smoothing_bound_xlow
    status: partial
    divergence: "Weaker in the constant: it carries the factor `1 + |t|` that the source's `X_*`
      form absorbs into a `T`-uniform `C^S`, because `Limit.dtMoment`'s streaming symbol is
      `(1+|t|)<k,eta>` on this carrier and the source hides that `t`-dependence inside a
      horizon-fixed constant; on a bounded horizon the two agree, which is
      `smoothing_bound_xlow_of_le_horizon`. It also carries the multi-index count `N_m` of
      `Limit.xlowNorm_sepsMoment_le`, and it is stated for the coefficient carrier's `X_low` rather
      than the source's Gevrey-weighted `X_*`. Sharper than the source in two respects, both
      recorded because they are findings rather than conveniences: no `q0Admissible` hypothesis is
      needed (unlike every product estimate on this carrier, `A3` never spends `d/2 < q_0`), and no
      sign condition on `t` is needed."
  - label: lem:P00-Smap
    declaration: smoothing_bound_xlow_of_le_horizon
    status: partial
    divergence: "The `T`-uniform form, which is the shape the source states (`C_{eps,T}` uniform
      over `t` in `[0,T]`). Same carrier divergence and same `N_m` factor as
      `smoothing_bound_xlow`; the `1 + |t|` divergence recorded there is CLOSED by this
      declaration."
tags:
  - landau-damping
  - p18
  - smoothing
  - velocity-moments
  - streaming
---

# `LandauDamping/Limit/Smoothing.lean`

P18 Layer C: **`A3` on the coefficient carrier**. `A3` is
`ImportedRegularizedEstimates.smoothing_bound` (`RegularizedVP/Field.lean:225`),

```
||S_eps h|| + ||D_t S_eps h||  <=  C^S ||h||,   t in [0,T].
```

`MATH-P16-smoothing-xast` prices it on `Xast d M` at 900-1400 lines across two repositories, needing
a mixed-transform convolution theorem present in neither repository nor in Mathlib, and records both
available routes as blocked. On the coefficient carrier the velocity moments are explicit *indices*
rather than a weight in the measure, the Leibniz expansion of `S_eps` across them is the landed
`Limit.sepsMoment`, and its per-summand Sobolev prices are landed with `eps`-**free** constants;
what remained was the `Finset.Iic` sum (Layer B) and one Gaussian sup bound (Layer A). This module
assembles them.

## Where the `eps` of `A3` lives, exactly

- `Limit.xlowNorm_sepsMoment_le` (Layer B) — the `S_eps` half. Constant depends on
  `(d, floor P.m)` and on **nothing else**.
- `xlowNorm_dtMoment_sepsMoment_le` — the `D_t S_eps` half. Constant carries
  `Limit.sepsGainConst 1 eps = O(1/eps)`.

The single place the Gaussian pays is the `gamma = 0` summand of the moment Leibniz expansion at the
one order the streaming bracket spends. **Any wording that calls `A3` `eps`-free on this carrier
without the `D_t` qualification is false.**

## The order collapse is the point

Section 4.4(iv) of `_formalization/endgame_strategy_2026-08-21.md` measured that every product and
streaming bound on this carrier consumes order `q+1` and produces `q`, so a Picard iteration does
not close in a single `xlowNorm`. Here the data hypotheses sit at order `q` and **only** at order
`q`: `sobolevNormQ_dtMoment_sepsMoment_le` feeds `Limit.sobolevNormQ_dtMoment_le` at `q+1` and pays
for that order with `Limit.sobolevNormQ_sepsMoment_le_gain_one` at `N = 1`, whose data lands at
`(q+1) - 1 = q`.

## Main definitions

- `smoothingConst` — `A3`'s constant on this carrier,
  `N_m Gamma + (1+|t|) N_m (#a d (1+floor m)) (C_1(eps) + Gamma)`. First summand is the `S_eps`
  half and is `eps`-free; second is the `D_t S_eps` half and is `O(1/eps)`.

## Main theorems

- `sobolevNormQ_dtMoment_sepsMoment_le` — the bracket of a smoothed moment at one index and one
  component, with the finiteness of the left-hand side. `Limit.sobolevNormQ_dtMoment_le` at
  `c = sepsMoment eps b`, its first summand priced by the order-gain form at `q+1` (**the only
  place in the packet where the Gaussian pays**) and its second by the `eps`-free form at `q`.
- `xlowNorm_dtMoment_sepsMoment_le` — the same summed over the moment index and the components.
  **`Limit.sum_sobolevNormQ_dtMoment_le`'s route does not apply**, and that is recorded in the
  docstring: it would give this in two lines from a size hypothesis at order `q+1` on
  `sepsMoment eps b`, but discharging that through `Limit.xlowNorm_sepsMoment_le` needs the datum at
  the higher order, which is exactly the coupling this packet removes.
- `smoothingConst_nonneg`, `smoothingConst_le_of_le_horizon` — the constant's positivity, and its
  monotonicity along a horizon, which is what turns the `t`-dependent bound into the `T`-uniform
  one.
- `smoothing_bound_xlow` — **`A3` on the coefficient carrier**, items 8 and 10 added. Every
  hypothesis is at order `q`. Neither `q0Admissible P q` nor `0 <= t` is needed, and both are
  dropped from the blueprint's display: that `A3` needs no admissibility of the Sobolev order here
  is a genuine finding, since every product estimate on this carrier spends `d/2 < q_0`.
- `smoothing_bound_xlow_of_le_horizon` — the `T`-uniform form, `C^S := smoothingConst d P eps T` on
  `0 <= t <= T`. This is the shape of the source's `lem:P00-Smap` and the form every consumer wants.

## Mathematical role

The estimate `DEC-GA-carrier` was decided on and is now closed by: `A3` exists on the coefficient
carrier at arbitrary velocity-moment budget, from landed pieces, in roughly the blueprint's
estimate.

## Downstream users

`Limit/ClosureTable.lean` (the inner `D_t S_eps` of `Limit.regQuadMoment`), and — by design —
P20's existence theory.

## Compatibility notes

- `smoothingConst` is a *different* constant from `RegularizedVP.smoothingConst`
  (`RegularizedVP/Concrete/Smoothing.lean`): same role, different carrier. They are in different
  namespaces (`Limit` versus `RegularizedVP`) and nothing relates them, which is the honest state of
  affairs under `DEC-GA-carrier`.
- The multi-index count `N_m` in every constant here is inherited from
  `Limit.xlowNorm_sepsMoment_le`; see `MATH-P18-xlow-cardinality`.

## Deferred tasks

`MATH-P18-xlow-cardinality` (the sharp constant, without the multi-index count). `GATE G-B`
(`DEC-GB-xlow-space`) is what P20 must resolve before this estimate becomes an existence theorem.
