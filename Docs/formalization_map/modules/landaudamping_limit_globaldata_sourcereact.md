---
module_path: LandauDamping/Limit/GlobalData/SourceReact.lean
import_path: LandauDamping.Limit.GlobalData.SourceReact
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p13-density-bootstrap-improvement
tags:
  - landau-damping
  - p23
  - global-data
  - density
  - measurability
---

# `LandauDamping/Limit/GlobalData/SourceReact.lean`

P23 **Layer I**, item I4: the two reaction terms `Density.THL` and `Density.Tnl` are **measurable**
in time at every mode — `GlobalData13.hTHLmeas` (P13 H18) and `hTnlmeas` (P13 H19).

## Main theorems

- `measurable_setIntegral_Ioc_zero` — a jointly measurable integrand, integrated over the *moving*
  window `(0,t]`, is measurable in `t`. The window is folded into the integrand as the indicator of
  the measurable set `{(t,tau) | 0 < tau <= t}`.
- `measurable_reactionTerm` — the shared engine, at **any** jointly measurable coefficient family
  multiplying the `l`-summand.
- `measurable_THL_Tnl_of_solution` — **item I4**, the engine at the two complementary region
  indicators.

## Mathematical role

**Why measurability and not continuity.** The region indicator `Density.indHL` is the indicator of
the *open* set `Density.HLregion`, so it is measurable in `(tau, xi)` and not continuous: as `tau`
crosses the region boundary the integrand jumps. `GlobalData13.hTHLmeas`/`hTnlmeas` ask only for
measurability, so this module proves exactly that. It is the same reason item I2 generalized
`Limit.integrable_thetaepsHeat_shift_mul` and `Limit.integrable_prod_thetaepsHeat_mul` from
`Continuous` to `Measurable`, on the same integrand.

**Both `t`-slots move.** The heat kernel's centre is `t*k` *and* the upper limit of the
`tau`-window is `t`, so the argument is run on the product `(t, tau)` and never fixes one of them:

1. `Limit.measurable_flatNlSum` (item I2) makes `(tau, xi) |-> r(k,xi) * sum_{l != 0} c(tau,xi,l) *
   (l-summand)` jointly measurable at any jointly measurable `c`, by turning the lattice `tsum`
   into a `Finset.sum` over `Limit.regModes`;
2. multiplying by the jointly continuous `Theta_eps(t*k - xi)` and integrating out `xi` keeps joint
   measurability in `(t, tau)` — `MeasureTheory.StronglyMeasurable.integral_prod_right'`;
3. `measurable_setIntegral_Ioc_zero` handles the moving window with the same lemma once more.

No integrability is assumed anywhere and none is needed: the Bochner integral of a non-integrable
function is `0`, and the cited Mathlib lemma carries no integrability hypothesis.

`Density.THL_eq_indHL` and the definitional unfolding of `Density.Tnl` are what put the two landed
definitions into the engine's shape; both are `mul_assoc` bookkeeping, as
`Gevrey/Density/BootstrapImprovement/Regions.lean` records.

## Downstream users

Item **I5** (`Limit.measurable_H_of_solution`) and item **I8**
(`Limit.globalData13_of_solution`), where the two conjuncts are the `hTHLmeas` and `hTnlmeas`
fields. `measurable_setIntegral_Ioc_zero` is used again by items I5 and I6.

## Compatibility notes

⚠ **No type ascription is used on the composite measurability terms.** Unifying an ascribed
`Measurable` statement against these integrands unfolds `Density.nlSummand` through its `tsum` and
does not terminate — the same measured hazard `Limit.split_integrability_of_solution` records. The
proof builds the composite with no expected type and closes with one `exact`.

The statement is at an abstract coefficient family `b` playing the role of `fun t => S.a t 0`; item
I8 instantiates it at the constructed solution. Every conclusion holds at **every** real `t`.

## Deferred tasks

`measurable_setIntegral_Ioc_zero` is general-purpose measure theory with nothing
Landau-damping-specific in it; promoting it to `AnalysisBase` is registered as
`PROM-P23-window-measurability`.
