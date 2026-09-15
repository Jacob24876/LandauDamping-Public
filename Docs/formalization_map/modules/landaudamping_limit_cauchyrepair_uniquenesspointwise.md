---
module_path: LandauDamping/Limit/CauchyRepair/UniquenessPointwise.lean
import_path: LandauDamping.Limit.CauchyRepair.UniquenessPointwise
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: thm:P15a-uniqueness
    declaration: unreg_uniqueness_pointwise
    status: partial
    divergence: "The conclusion is now the source's own literal pointwise equality of the two
      coefficient fields, not the `coeffMeasure d d`-a.e. equality of `Limit.unreg_uniqueness`; what
      the statement adds in exchange is fibrewise continuity of BOTH coefficient families in the
      velocity frequency (`hcont`, `hcont'`), which the source's class `U` does not carry. Every
      other divergence is inherited verbatim from `Limit.unreg_uniqueness`: the class `UnregClass`
      (whose own divergence from the source's `U` is recorded on `CauchyRepair/UniqClass.lean`), the
      pair-level analytic licences `UnregDiffLicense`, and the `GATE-H1` energy identity `henergy`
      carried as a hypothesis rather than a theorem. The added hypothesis is NOT vacuous: R8's
      `Limit.EpsilonLimitSetup.continuous_limitCoeffRep_freq` is a landed coefficient family
      satisfying it, which is exactly what `Limit.unreg_uniqueness`' docstring said this repository
      lacked (`MATH-P10a-uniqueness-continuity-witness`, now stale)."
tags:
  - uniqueness
  - cauchy-repair
  - almost-everywhere
  - continuity
---

# `thm:P15a-uniqueness` with a pointwise conclusion

## Main theorems

- `eq_of_ae_eq_coeffMeasure_of_continuous_fibre` — **the measure-theoretic upgrade, stated once**: two coefficient fields that agree `coeffMeasure d n`-a.e. and are continuous in the velocity frequency on every lattice fibre are equal. `coeffMeasure` is `Measure.count ⊗ volume`, a `count`-null set is empty, and `Continuous.ae_eq_iff_eq` closes each fibre because `volume` on `EuclideanSpace ℝ (Fin n)` is an open-positive measure. Nothing about Landau damping enters.
- `unreg_uniqueness_pointwise` — **`thm:P15a-uniqueness` with the source's own conclusion `f = g`**: two solutions of `eq:unreg-profile` in the class `𝒰`, sharing equilibrium and initial datum and with continuous coefficient fibres, agree at *every* `(k, η)`, at every retained multi-index and every horizon time.

## Mathematical role

`Limit.unreg_uniqueness` (`CauchyRepair/Uniqueness.lean`) concludes a.e. equality and its docstring
records why the obvious repair — add a continuity hypothesis — was deliberately declined: at the
time it was written, "this repository has no continuity witness for a coefficient family, so the
strengthened statement would have no confirmed non-vacuous instance"
(`MATH-P10a-uniqueness-continuity-witness`).

**That reason is now stale**, and this module is the consequence. R8 landed
`Limit.EpsilonLimitSetup.continuous_limitCoeffRep_freq` (`Limit/EpsilonLimit/PointwiseGevrey.lean`):
the `ε`-limit's canonical `α = 0` representative is continuous in the velocity frequency at every
lattice mode and every time of the closed horizon, as a uniform limit of continuous functions. So
the strengthened statement has a confirmed instance, and the a.e. narrowing of
`MATH-P10a-uniqueness-ae` is repaired here rather than merely disclosed.

The upgrade lemma is deliberately separated from its application: the lattice direction contributes
nothing but "counting measure has no nonempty null set", and the velocity direction nothing but
`Continuous.ae_eq_iff_eq`, so the argument is one lemma with no analysis in it. Its consumer in the
`ε`-limit world is `Limit/EpsilonLimit/UniquenessTransfer.lean`.

## Downstream users

`Limit/EpsilonLimit/UniquenessTransfer.lean` — both declarations, to turn a.e. equality of two
`ε`-limits' `α = 0` representatives into equality of their reconstructed classical solutions.

## Compatibility notes

`eq_of_ae_eq_coeffMeasure_of_continuous_fibre` is stated at the general pair `(d, n)` and mentions
no Landau-damping object; it is a **promotion candidate to `AnalysisBase`**, next to
`CylinderFourier.Internal.CountLp.eq_of_ae_eq_count`, whose `count`-half it repeats on the lattice
leg. It is kept here for now because this packet's only consumer is in this repository; see
`MATH-R9-ae-upgrade-promotion`.

The continuity hypotheses are fibrewise in `η` only. No joint continuity in `(k, η)` is asked for
and none would be natural — the lattice carries the discrete topology, so fibrewise continuity *is*
joint continuity there, and asking for the joint form would only obscure which factor does the work.

## Deferred tasks

- Promotion of `eq_of_ae_eq_coeffMeasure_of_continuous_fibre` to `AnalysisBase`
  (`MATH-R9-ae-upgrade-promotion`).
- **Page status is `partial`, matching `CauchyRepair/Uniqueness.lean`, and deliberately.**
  `eq_of_ae_eq_coeffMeasure_of_continuous_fibre` is unconditional, but
  `unreg_uniqueness_pointwise` inherits `unreg_uniqueness`' undischarged `GATE-H1` energy identity
  `henergy` — a residual hypothesis the register names in `MATH-P15a-uniqueness-assembly`, not a
  reusability quantifier. The page therefore stays conditional even though the continuity
  hypotheses this module *adds* do have a landed witness.
