---
module_path: LandauDamping/Limit/GlobalData/QuadEnvelope.lean
import_path: LandauDamping.Limit.GlobalData.QuadEnvelope
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - shear
  - finite-mode-support
  - measurability
  - gevrey
---

# `LandauDamping/Limit/GlobalData/QuadEnvelope.lean`

P22 **Layer E part 2** — the two shear objects at a finitely supported field, and blueprint item
E2.

## Main theorems

- `shearMulCoeff_eq_finsetSum_of_support`, `commCoeffW_eq_finsetSum_of_support` — the two lattice
  `tsum`s as `Finset` sums.
- `summable_of_support_subset` — a family supported in a `Finset` is summable.
- `summable_shearMulCoeff_mode`, `summable_drop_mode`, `summable_commCoeff_mode` — the `ℓ`-series
  of `Limit.ShearCancelLicence`'s `h1`, `h2` and of `Limit.RegQuadLicence`'s `hLeib`.
- `aestronglyMeasurable_finsetSum_fun` — a pointwise `Finset` sum of measurable fibres, in the
  `fun η => ∑ …` spelling.
- `continuous_sepsDerivSymbol_fibre` — the mismatch symbol's velocity fibre.
- `aestronglyMeasurable_shift` — a translated fibre stays measurable.
- `aestronglyMeasurable_shearMulCoeff_of_support`, `aestronglyMeasurable_shearDot_of_support` —
  fibrewise measurability of the two shears.
- `aestronglyMeasurable_commCoeffW_of_support`, `aestronglyMeasurable_shearPairingIntegrand` —
  fibrewise measurability of the commutator and of the `(k, ℓ)`-integrand.
- `gevBound_shearMulCoeff_of_support` — blueprint item **E2**: the shear of a finitely supported
  field against a Gevrey-bounded datum at a **bounded** outer multiplier.

## Mathematical role

`Limit.shearMulCoeff` and `Limit.commCoeffW` are lattice `tsum`s, hence total and equal to Mathlib's
junk `0` off the summable set. At the regularized field `Limit.fieldCoeff ε W c t` they are not:
`Π_ε` has finite mode support (`Limit.fieldCoeff_eq_zero_of_not_mem_regModes`), so both series are
`Finset` sums over `Limit.regModes`. That single fact discharges, at once, every `Summable`-in-`ℓ`
clause of the two bundles, fibrewise measurability of both objects, and their Gevrey envelopes —
`Limit.gevBound_shear_shift` at each of the finitely many modes, exactly as
`Limit.gevBound_shearDot_of_support` does for `Limit.shearDot`.

**This is the only place `Π_ε` is used in Layer E**, and it is why no lattice decay of the field is
needed — the mechanism `Limit/Existence/Gevrey/Terms.lean` records for P20b Part B.

`Limit.shearMulCoeff` evaluates its multiplier at the **outer** frequency, so the multiplier is not
part of the shear: it contributes a bare `‖μ‖ ≤ K` to every bound and a measurability clause of its
own. All five shapes of the blueprint's §1 table have a bounded, fibrewise-continuous multiplier —
constants, `Nonlinear.dtSymbol`, and `Nonlinear.sepsDerivSymbol`.

## Downstream users

`Limit/GlobalData/{QuadCancel,QuadGevrey,QuadForcing,QuadEst}.lean`.

## Compatibility notes

- **`aestronglyMeasurable_shearDot_of_support` has no a.e.-summability hypothesis**, where the
  landed `Limit.aestronglyMeasurable_shearDot` carries one. The landed lemma is stated at an
  arbitrary field; finite mode support is what discharges the extra clause.
- **`aestronglyMeasurable_finsetSum_fun` exists because of a unification failure, not a
  mathematical one.** `Finset.aestronglyMeasurable_sum` is stated at the *function* sum
  `∑ i ∈ s, f i`; unifying that against `fun η => ∑ i ∈ s, f i η` is higher-order and Lean reports a
  stuck `ContinuousAdd ?m` instead. One `Finset.sum_apply` is the whole fix, and it is isolated here
  so the three measurability proofs stay three lines each.
- **`gevBound_shearMulCoeff_of_support` needs `0 ≤ s ≤ 1` and `|t| ≤ T`**, both inherited from
  `Limit.gevBound_shear_shift`'s `mixedBracket_rpow_add_le`. Consumers instantiate at
  `s := P.sstar` (admissible by `P.hs_lo`, `P.hs`, `P.hsstar`) and `T := |t|`, so no sign or size
  condition on the time survives.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** Nothing here formalizes a displayed statement; these are the analytic
  side conditions `ass:P08-S` supplies silently.
- **`HYG-axioms-audit-hard-cap`** — not added to `Meta/AxiomsAudit.lean`.
