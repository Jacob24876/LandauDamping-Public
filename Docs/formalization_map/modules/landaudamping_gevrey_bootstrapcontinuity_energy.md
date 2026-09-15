---
module_path: LandauDamping/Gevrey/BootstrapContinuity/Energy.lean
import_path: LandauDamping.Gevrey.BootstrapContinuity.Energy
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p14-global-bootstrap-closure
alignment:
  - label: lem:P14-pointwise-cont
    declaration: continuousOn_gevreyNormB_fixed
    status: partial
    divergence: `hmeas` and `hfin` are added hypotheses; `hfin` is unavoidable, since
      `toReal ⊤ = 0` makes the statement vacuous without it, and it is the guard
      `InitialBounds.SmallData.finite` and `CarrierDomination.norm_sq_le_gevreyNormB_sq`
      already carry.
  - label: lem:P14-pointwise-cont
    declaration: continuousOn_gevreyNormB_curve
    status: partial
    divergence: `hmod : EnerModulus P fcoeff q` -- that the abstract `fcoeff` has a modulus
      of continuity in the `𝖡`-surrogate norm -- is an added hypothesis, because the
      coefficient family of `Ener_ε` is an abstract input with no function space fixed. It is
      the source's own term `I(t) → 0` verbatim, i.e. the weakest hypothesis this proof can
      run from; what is owed is a proof of it from a solution, not a function space, and that
      is register entry `DEC-P19-ener-modulus`. Two landed sufficient conditions discharge it
      (`enerModulus_of_xast_curve`, `enerModulus_of_gevrey_continuity`). This statement is
      strictly more general than the superseded `X_*`-curve form it replaces.
  - label: cor:P14-g-cont
    declaration: continuousOn_enerFun
    status: partial
    divergence: inherits the added hypothesis `hmod` of `continuousOn_gevreyNormB_curve` --
      the modulus of continuity of the abstract `fcoeff` in the `𝖡`-surrogate norm --
      together with that lemma's `hmeas` and `hfin`, all quantified over the multi-index set
      `|α| ≤ ⌊m⌋₊` that the sum runs over. Register entry `DEC-P19-ener-modulus`.
  - label: cor:P14-Ener-cont
    declaration: continuousOn_Ener_eps
    status: partial
    divergence: inherits the added hypothesis `hmod` of `continuousOn_gevreyNormB_curve` --
      the modulus of continuity of the abstract `fcoeff` -- and with it `hmeas` and `hfin`.
      Register entry `DEC-P19-ener-modulus`. Nothing else is weakened; the running supremum
      step is unconditional.
  - label: def:P14-quantities
    declaration: monotoneOn_Ener_eps
    status: partial
    divergence: inherits `hmod`, only via the `BddAbove` that
      `RunningSup.bddAbove_image_Icc` derives from continuity.
tags:
  - bootstrap-quantities
  - continuity
  - energy
  - coefficient-side
  - gevrey
  - landau-damping
---

# Continuity and monotonicity of `Ener_ε`

P14 Part 4, energy side: the summand `g_α(t) = ‖𝖡(t,∇)(v^α f_ε(t))‖` is continuous on `[0, ∞)`,
hence so is its finite velocity-moment sum, hence so is the running supremum `Ener_ε` — which is
also nondecreasing. These are the two facts the clopen bootstrap of `sec:P14-closure` needs of
the energy quantity.

## Main definitions

- `bNormIntegrand` — the real integrand `W^B_t(k,η)² ‖a(k,η)‖²` of the `𝖡`-surrogate functional.

## Main theorems

- `bNormIntegrand_nonneg`, `ofReal_bNormIntegrand`, `aestronglyMeasurable_bNormIntegrand` — the
  three routine facts about that integrand.
- `weightedCoeffSq_toReal_eq_integral` — the Bochner form `(𝓜(W^B_t,a)).toReal = ∫ W² ‖a‖²`.
- `integrable_bNormIntegrand_zero`, `bNormIntegrand_le_zero`, `continuous_bNormIntegrand_time` —
  the three inputs of dominated convergence: the dominating function, the domination, the
  pointwise continuity in time.
- `continuousOn_gevreyNormB_fixed` — `lem:P14-pointwise-cont`, term `II` (field frozen).
- `weightedCoeffSq_B_ne_top_of_zero`, `abs_gevreyNormB_sub_le` — finiteness transfer off `t = 0`,
  and the sharp (constant-`1`) reverse triangle inequality in the coefficient argument.
- `continuousOn_gevreyNormB_curve` — `lem:P14-pointwise-cont`, assembled.
- `continuousOn_enerFun`, `continuousOn_Ener_eps` — `cor:P14-g-cont` and `cor:P14-Ener-cont`.
- `monotoneOn_Ener_eps` — the nondecreasing clause of `def:P14-quantities`, energy side.

## Mathematical role

The source proves pointwise continuity by the split
`|g_α(t) − g_α(t₀)| ≤ I(t) + II(t)`, where `II` moves only the **symbol** `𝖡(t,·)` and `I` moves
only the **field** `v^α f_ε`. Both halves are separated here rather than argued inline.

`II` is `continuousOn_gevreyNormB_fixed`. It is dominated convergence on `coeffMeasure d d`, with
the source's own dominating function: for `0 ≤ t` the Gevrey radius satisfies `λ(t) ≤ λ(0)`
(`lam_le_lam_zero`) and the weight increases with its radius, so the integrand at any such time
is below the integrand at `t = 0`, whose integral is `𝓜(W^B_0, a)` and is finite by `hfin`. The
Lean route runs through `weightedCoeffSq_eq_lintegral` to a single `∫⁻`, converts it to a Bochner
integral by `MeasureTheory.integral_eq_lintegral_of_nonneg_ae`, and then applies
`MeasureTheory.continuousWithinAt_of_dominated` at each `t₀ ∈ Set.Ici 0`. Note that no factor `2`
or `4` appears: the source's `4` came from expanding a *difference* of symbols, which dominated
convergence on the integrand itself does not require.

The half-line restriction on the three domination helpers is deliberate and is a hedge, not a
weakening of anything stated: today's `lam_le_lam_zero` holds at every real `t`, but register
entry `DEC-10` records that Slice B's tail-integral radius grows as `t` decreases, so that lemma
must be gated at `0 ≤ t` when Slice B lands. Asking for `0 ≤ t` here — the only regime P14 uses —
keeps this module off `DEC-10`'s consumer-audit list.

`I` is `abs_gevreyNormB_sub_le` followed by `hmod`. The constant in that reverse triangle
inequality must be **exactly `1`**: it enters a limsup that has to vanish, and any constant `> 1`
leaves a non-zero residue. That is why it is built on the sharp coefficient-field Minkowski
inequality `CylinderFourier.coeffNorm_add_le` and not on the crude `weightedCoeffSq_add_le`,
whose constant is `4` and which would not close the argument.

Above the summand, everything is the running-supremum layer: `Ener_eps P fcoeff` **is**
`RunningSup.runningSup (EnergyBootstrap.enerFun P fcoeff)` definitionally, so `cor:P14-Ener-cont`
is `RunningSup.continuousOn_runningSup` (which is `lem:P14-running-sup`) applied to
`cor:P14-g-cont`, and the nondecreasing clause is `RunningSup.monotoneOn_runningSup`.

## Why the page is `partial`

`hmod` is an undischarged hypothesis in this repository. It says the abstract coefficient family
`fcoeff` has a modulus of continuity in the `𝖡`-surrogate norm — one `Tendsto` per base point and
multi-index, which is exactly what the three consumers use and nothing more. That is register entry
`DEC-P19-ener-modulus`, and it is the reason `MATH-bootstrap` stays open: the *mathematics* of
`cor:P14-Ener-cont` is complete here, and what remains is to prove `EnerModulus` for the coefficient
family of an actual solution of the regularized equation.

**Superseded 2026-08-22 (P19 Layer A).** This section used to say that `hdiff` — domination by an
`X_*`-continuous curve — was the hypothesis, and that register entry `D-4`, the `fcoeff ↔ X_*`-curve
identification, was what it waited on. Reading this file's own proof showed that the `X_*` triple
`(x, hxcont, hdiff)` was consumed at exactly one place to build one `Tendsto`, so the carrier was
never load-bearing. The hypothesis is now that `Tendsto`, and the `X_*` form survives as the
*sufficient condition* `enerModulus_of_xast_curve` (`Gevrey/GlobalClosure/EnerModulus.lean`) — which
is what keeps `XastBridge/Domination.lean`'s `gevreyNormB_le_xastNorm` with a live consumer. No
mathematics is owed by this module either way.

## Compatibility notes

`continuous_lam` is imported from `LandauDamping/Echo/Defs.lean`, which is where it currently
lives (as `LandauDamping.Echo.continuous_lam`, not `LandauDamping.continuous_lam`). The concurrent
`DEC-10` Slice B packet relocates it to `Gevrey/Radius.lean`; when that lands, the
`import LandauDamping.Echo.Defs` line at the head of this module must be deleted, since
`Gevrey/Radius.lean` is already pulled in transitively. The `TODO` at the import and register
entry `DEC-10` both record it.

## Downstream users

The closure argument of `sec:P14-closure` (`Gevrey/GlobalClosure.lean`): continuity feeds the
closedness half of the clopen argument and monotonicity the advancing half.

## Deferred tasks

- Discharging `hmod` needs a proof of `EnerModulus` for the coefficient family of a solution of
  the regularized equation, register entry `DEC-P19-ener-modulus`.
- Re-point the `LandauDamping.Echo.Defs` import once `DEC-10` Slice B lands.
