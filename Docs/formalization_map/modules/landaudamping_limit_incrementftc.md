---
module_path: LandauDamping/Limit/IncrementFTC.lean
import_path: LandauDamping.Limit.IncrementFTC
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: rem:P15-duhamel-standing
    declaration: xscatNorm_sub_le_envelope_of_hasDerivAt
    status: partial
    divergence: "not the source's Duhamel identity, and not a proof of it: this is the CALCULUS
      HALF of the re-contracted flag-F5 field, stated conditionally. It derives
      `ScatteringData.duhamelIncrement`'s exact conclusion from four hypotheses -- fibrewise
      `HasDerivAt` on the closed window, fibrewise interval integrability of the derivative, joint
      measurability of the derivative on `CoeffIndex d d x R`, and a fibre-`L^2` bound of the
      derivative by the mode-sum envelope -- three of which are unlanded in this tree at the
      epsilon limit. The source's own step is the physical-space Hoelder bound
      `norm(Phi G)_{L^2} <= norm(Phi)_{L^inf} norm(G)_{L^2}`, which is a Plancherel statement on
      this coefficient carrier; nothing here supplies it, and nothing here needs it. Register
      entry `MATH-P15-duhamel-F5`, trigger (b)."
tags:
  - landau-damping
  - p15
  - scattering
  - minkowski
  - duhamel
---

# `LandauDamping/Limit/IncrementFTC.lean`

The calculus half of flag F5 on the re-contracted statement: fundamental theorem of calculus in
the coefficient fibre, Minkowski's integral inequality in the time parameter.

## Main theorems

- `xscatNorm_sub_le_of_hasDerivAt` — the `X_scat` increment of a fibrewise-differentiable
  coefficient family is bounded by `#{|α| ≤ N_scat}` times the time integral of any `ℝ≥0∞` control
  on the derivative's fibre-`L²` norm.
- `xscatNorm_sub_le_envelope_of_hasDerivAt` — the same statement in
  `ScatteringData.duhamelIncrement`'s own shape, against `Limit.streamFieldEnvelope`.

## Mathematical role

`sobolevWeight 0` is the constant weight `1`, so each summand of `xscatNorm` is an
`L²(coeffMeasure d d)` norm (`Limit.sobolevNormQ_zero_eq_eLpNorm`). At a fixed coefficient index
the increment is ordinary FTC. Crossing from that fibrewise identity to the `L²` norm of the
increment is Minkowski's integral inequality over the time parameter, and that is the only
nonelementary step in the chain.

⚠ **Correction of record.** The R10 re-pricing of `MATH-P15-duhamel-F5` listed that inequality
(its item R4) as "absent in both repositories, general-purpose, and therefore `AnalysisBase`'s to
own". It is in fact already landed there for arbitrary σ-finite/s-finite measures and every
`1 ≤ p < ∞` — `FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general`,
`AnalysisBase/HarmonicAnalysis/ApproximateIdentityL2.lean` — and is already used in this
repository by `Limit/RegularizerError/HeatDiff.lean`. The census that reported it missing looked
only at `Cylinder/Weighted/CoeffSqMinkowski.lean` (binary) and `Base/CountableMinkowskiL2.lean`
(`ℕ`-indexed). Nothing general-purpose is added here: `coeffMeasure d d` is σ-finite by
`instSigmaFiniteCoeffMeasure`, and the specialization to `X_scat` is this project's own.

## Downstream users

None yet, by construction — see the deferred tasks. The intended consumer is whichever packet
first builds a `Limit.ScatteringData` instance from the project's own solution.

## Compatibility notes

**Statused `partial`, deliberately, and by the page-status criterion rather than by the
`alignment:` row.** Both theorems here are conditional on hypotheses that answer *no* to the
witness test: three of the four inputs of `xscatNorm_sub_le_envelope_of_hasDerivAt` (items 2–4
below) have no proof anywhere in this repository for any concrete family, and the two theorems
have no consumer outside this file. That is the `DecayTransfer` shape, not the `SummaryExport`
shape — the conditionality is a **gap**, not reusability — so the page must not read
`production` even though the Lean is unconditional in its own terms and the file has no `sorry`.

The core theorem is on any `t ≤ t'`; the envelope corollary additionally needs `0 ≤ t`, since
`Limit.streamFieldEnvelope` is only nonnegative on the forward half-line. No decay rate `g` is
privileged — the corollary holds at every `g`, which is what lets it feed both
`Limit.scatIncrement_le` (`g = 0`) and `Limit.scatIncrement_le_decay` (general `g`).

## Deferred tasks

`MATH-P15-duhamel-F5` stays **open**, narrowed to three unlanded analytic inputs plus a moment
budget. At the `ε`-limit unregularized profile family, as of 2026-09-06:

1. **Fibrewise `HasDerivAt`** — landed
   (`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep`), but only on the **open**
   `Ioo 0 T` of a single horizon, and under the budget `N + q ≤ ⌊m⌋` with `d < 2q` and
   `|γ| + 1 ≤ N`. At `|α| ≤ N_scat` that reads `N_scat + 1 + q ≤ ⌊m⌋`, strictly more than
   `ScatteringData.hNscat`'s `N_scat + 1 ≤ ⌊m⌋`: the bundle would have to buy `q > d/2` further
   moments. That is the "pay a small extra order" case, and paying it is a further edit to the
   bundle, worth making only when an instance is actually under construction.
2. **Fibrewise interval integrability of the derivative** — not landed. The tree contains no
   `IntervalIntegrable` statement at `Limit.unregProfileRhs`; the only landed integrability is the
   hypothesis field `Limit.EpsilonLimitEquationSetup.rhs_intervalIntegrable`, at `regProfileRhs`
   and `ε > 0` only.
3. **Joint measurability of the derivative on `CoeffIndex d d × ℝ`** — not landed, and it is what
   Tonelli inside Minkowski consumes. Nearest input:
   `Limit.EpsilonLimitEquationSetup.continuousOn_limitCoeffRep_prod` (joint continuity in
   `(t, η)` at a fixed mode, `α = 0` only) composed with
   `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`.
4. **The fibre-`L²` bound by the envelope** — not landed in this shape.
   `Limit.norm_unregProfileRhs_le_of_sup` has the right constant, the field's `ℓ¹` mode sum, which
   `Nonlinear.field_l1_le_one_bracket` converts to `streamDensityNorm` — but it is a pointwise
   bound growing in `‖η − τk‖`, not an `L²` one.
   `Limit.EpsilonLimitEquationSetup.norm_unregProfileRhs_limit_le` is `L²`-summable but at a
   `τ`-**uniform** constant, which cannot produce a decaying integrand.

None of 2–4 is a Plancherel bridge, a Hölder inequality at the cylinder, or a Gevrey membership at
`α ≠ 0`; those three were residuals of the *sup-norm* statement and the re-contraction removed
them. Independently of all of this, the field is not dischargeable anywhere today:
`MATH-R6-scatteringdata-unconstructed` (no instance but `scatteringData_zero`),
`MATH-P15E-global-pointwise-representative` (the `ε` limit is horizon-indexed), and
`MATH-R10-continuity-sign-convention` (the bundle's `hcurrent` is, as spelled, unsatisfiable at any
equation-solving family).
