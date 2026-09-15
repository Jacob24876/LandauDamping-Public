---
module_path: LandauDamping/RegularizedVP/Concrete/SingleMode.lean
import_path: LandauDamping.RegularizedVP.Concrete.SingleMode
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00b-xast-continuation
tags:
  - regularized-vp
  - non-degeneracy
  - witness
  - single-mode
  - plancherel
  - landau-damping
---

# The single-mode carrier witness, and the field it makes nowhere-vanishing

The analytic half of `MATH-P16-nondegeneracy` (blueprint item 26 of `P16a`): a carrier datum at
which the concrete field `E_ε` of `eq:P00-field-functional` is nonzero at **every** spatial
point. `Concrete/Nondegeneracy.lean` reads that at the bundle.

## Main definitions

- `coeffWindow` — the velocity-frequency window of the witness, the closed unit ball. Nothing
  about it matters beyond compactness and `0 < vol < ∞`.
- `singleModeSet` — the witness's support in coefficient space, `{k₀} ×ˢ coeffWindow`.
- `singleModeCoeff` — the prescribed coefficient family: the `L²` class of that set's indicator,
  an `indicatorConstLp`. Nonnegative-real-valued and supported at one lattice mode, which are the
  only two properties the argument uses.
- `singleModePhys` — the physical-side witness `Fcyl.symm (singleModeCoeff …) ∈ L²_{z,v}`.
- `singleModeXast` — **the carrier witness** `x_{k₀} ∈ X_*` at budget `M = 0`, the physical
  witness read in the carrier. Legitimate only because `μ_0 = μ_phys`.
- `singleModeHeatIntegrand` — the integrand of the witness heat convolution at time `0`: the
  strictly positive heat kernel `Θ_ε(-ξ)`, cut to the window. No Fourier symbol appears — the
  recovery is the plain inclusion (`DEC-7`, gate `G3` branch (P-A)), so the recovered coefficient
  family **is** the prescribed one.

## Main theorems

- `Aindex_zero`, `weightPM_zero` — at `M = 0` the velocity index set is `{0}` and the polynomial
  weight is the constant `1`.
- `muXast_zero` — **the carrier measure degenerates at `M = 0`**: `μ_0 = μ_phys`, so the carrier
  is `CylinderFourier.CylinderL2 d d` and `Fcyl` is available on it. Propositional, not `rfl`.
- `measurableSet_coeffWindow`, `isCompact_coeffWindow` — the window is measurable and compact.
- `volume_coeffWindow_pos`, `volume_coeffWindow_ne_top` — and has finite, nonzero volume. Those
  four are the only facts about the window the argument uses.
- `measurableSet_singleModeSet`, `coeffMeasure_singleModeSet` — the witness support is measurable
  and has coefficient measure exactly the window's volume, the lattice factor of `coeffMeasure`
  being **counting** measure.
- `coeffMeasure_singleModeSet_ne_top`, `coeffMeasure_singleModeSet_ne_zero` — hence finite and
  nonzero, which is what `indicatorConstLp` and the non-vanishing need.
- `coeFn_singleModeCoeff`, `singleModeCoeff_ne_zero` — the prescribed family's representative and
  its non-vanishing.
- `Fcyl_singleModePhys`, `memLp_singleModePhys`, `coeFn_singleModeXast`, `coeFn_singleModeXast_muPhys` — the transport of the prescribed family onto the carrier and back.
- `Aalpha_zero_singleModeXast` — **`A₀` sends the carrier witness back to the physical witness**,
  `A₀` being multiplication by `v⁰ = 1`. This is the `M = 0` measure collapse and nothing else.
- `singleModeXast_ne_zero` — the carrier witness is nonzero.
- `continuous_thetaepsHeat_neg` — continuity of the reflected heat kernel, the one regularity
  input the integrability of the heat integrand needs.
- `ofReal_singleModeHeatIntegrand` — the complexified integrand in the form the density-trace
  integral presents it: the heat kernel times the recovered fibre indicator.
- `ae_coeffFieldOf_singleMode` — **the recovered family, fibrewise**: for every mode, a.e. in the
  velocity frequency, the recovered coefficient is the witness indicator itself.
  `coeFn_singleModeCoeff` is a `coeffMeasure`-a.e. identity, and `ae_slice_of_ae_coeffMeasure`
  turns it into an honest a.e. identity in *each* fibre.
- `ae_coeffFieldOf_singleMode_of_ne`, `ae_coeffFieldOf_singleMode_self` — that identity split
  into the dead modes and the live one.
- `singleModeHeatIntegrand_nonneg`, `support_singleModeHeatIntegrand`, `integrable_singleModeHeatIntegrand` — the heat integrand's sign, support and integrability.
- `integral_singleModeHeatIntegrand_pos` — **the witness heat integral at time `0` is strictly
  positive**: a strictly positive continuous function over a compact set of positive measure.
- `densityTrace_singleMode_of_ne` — off the live mode the density trace is `0`, at every time.
- `densityTrace_singleMode_self_ne_zero` — **at the live mode it is nonzero**, `Π_ε(k₀) = 1` and
  the heat integral being strictly positive.
- `fieldCoeff_singleMode_of_ne`, `fieldCoeff_singleMode_self_ne_zero` — the field coefficient
  vanishes off `k₀` and is nonzero at `k₀`, given `k₀ j ≠ 0` and `Ŵ(k₀) ≠ 0`.
- `field_singleMode_ne_zero` — **the witness field vanishes at no spatial point.** The headline
  of this module.

## Mathematical role

`Concrete/Assemble.lean` discharges every field of `ass:P00B-imported-estimates`, but a bundle
whose field functional were identically zero would discharge them too. This module builds the
object that rules that out. The route, all of it forced by what is already landed:

1. `M = 0` degenerates the velocity weight (`muXast_zero`), which is the *only* reason the budget
   is fixed there: it makes the carrier an unweighted `L²`, so `Fcyl.symm` can realize a
   prescribed coefficient family in it.
2. The family is a single-mode indicator, so `MemLp` is `indicatorConstLp` and no convergence
   analysis is needed.
3. The physical recovery is the plain inclusion `A₀` (`Concrete/Recovery.lean`, gate `G3`
   branch (P-A)), and `Aalpha_zero_singleModeXast` says `A₀` sends the carrier witness back to the
   physical one, so the recovered family **is** the prescribed indicator: still single-mode, still
   nonnegative in its live fibre, with no symbol in between. Under the reverted branch (P-B) the
   same step went through `physicalOf_realizes` and carried the Gevrey symbol; that symbol was
   strictly positive and so contributed nothing but bookkeeping, which is one measure of how
   little the Gevrey recovery was doing here.
4. At `t = 0` the regularizer's heat convolution is therefore an integral of a strictly positive
   continuous function over a compact set — strictly positive, by `thetaepsHeat_pos` alone.
5. `field_eq_finsum` reads the field as a **one-term** sum. A single Fourier mode never vanishes,
   so the field is nonzero at every point and **no Fourier-uniqueness argument appears anywhere**.

## Compatibility notes

- The hypotheses `k₀ ≠ 0`, `latticeNorm k₀ ≤ ε⁻¹` and `Ŵ(k₀) ≠ 0` are constraints on the
  *choice* of witness, not conditionality of the result; `Concrete/Nondegeneracy.lean`'s
  `exists_linearizedBundle_nondegenerate` discharges all three at concrete data. `k₀ ≠ 0` forces
  `0 < d` — the companion of `MATH-P08-witness-dim-positive`.
- **Signature change at the `G3` reversal (2026-08-21).** The whole chain from
  `ae_coeffFieldOf_singleMode` to `field_singleMode_ne_zero` carried `{r s : ℝ} (hr : 0 ≤ r)` while
  the recovery was `m(D)⁻¹`; those arguments are gone, `singleModeFibre` and `singleModeDensity`
  with their three lemmas are gone (the fibre is the bare indicator and the density the bare heat
  kernel), and `ofReal_singleModeHeatIntegrand` replaces `singleModeHeatIntegrand_apply`.
- `M = 0` is a witness regime, not the intended one. `def:P00-Xast` wants `M ≫ d`, and at `M = 0`
  the carrier's embedding clauses are degenerate (`P_0 ≡ 1`, so `X_*` is just `L²_{z,v}`). A
  witness at large `M` would need a coefficient family whose inverse transform is polynomially
  weighted `L²` — a Gaussian rather than an indicator — a strictly heavier construction.
- `coeFn_singleModeXast_muPhys` transports along `muPhys ≪ muXast` rather than rewriting the
  measure: `rw [muXast_zero]` inside `Xast d 0` is not motive-correct, the carrier type depending
  on the measure.
- `fourierMode_ne_zero` is proved inline inside `field_singleMode_ne_zero` rather than as a named
  lemma next to `fourierMode` in `Base/FieldTrace/Field.lean`, which is where it belongs. Placing
  it there would rebuild 143 of the repo's 289 modules for a three-line positivity fact; recorded
  as `HYG-P16-fourier-mode-ne-zero`, to be moved the next time that file is touched for other
  reasons.

## Downstream users

- `Concrete/Nondegeneracy.lean` — the witness read at `linearizedBundle`.
- `Concrete/QuadraticNondegeneracy.lean` — the same witness read at `quadraticBundle`. That
  transfer is a wrapper rather than a refactor precisely because gate `G3`'s reversal leaves a
  single `physRep` shared by both bundles; the chain here is stated at `physicalOf d 0`.
- `Concrete/Smoothing.lean` — imports this module for the `M = 0` carrier collapse
  (`muXast_zero`, `Aindex_zero`, `weightPM_zero`).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `HYG-P16-fourier-mode-ne-zero` — relocate the inline mode-non-vanishing fact to
  `Base/FieldTrace/Field.lean`.
