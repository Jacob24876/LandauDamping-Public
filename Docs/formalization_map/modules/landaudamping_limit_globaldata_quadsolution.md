---
module_path: LandauDamping/Limit/GlobalData/QuadSolution.lean
import_path: LandauDamping.Limit.GlobalData.QuadSolution
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - licence
  - solution
---

# `LandauDamping/Limit/GlobalData/QuadSolution.lean`

P22 **Layer E part 7** — the two licence bundles at a constructed `Limit.RegProfileSolution`. This
is the module the register entry `MATH-P22-quad-pairing-licences` names as its trigger.

## Main theorems

- `regQuadLicence_of_solution` — `Limit.RegQuadLicence` at a `Limit.RegProfileSolution`, on
  `Set.Ici (0 : ℝ)`.
- `quadEstLicence_of_solution` — `Limit.QuadEstLicence` at the same.
- `regQuadLicence_of_solution_of_conj` — the same as the first, with `hconj` supplied from
  `ass:P08-W`'s reflection symmetry rather than assumed at the field.

## Mathematical role

`Limit.regQuadLicence_of_gevBound` and `Limit.quadEstLicence_of_gevBound` discharge the two bundles
at an arbitrary moment family carrying the inputs below. This module reads those inputs off a
genuine solution:

* the **polynomial order-`0` envelope** on the whole family is
  `Limit.exists_regProfileSolution_globalData13_unconditional`'s third conclusion, at
  `EnvBound.mono_order`;
* the **Gevrey envelope** on the truncated range is its *eighth* conclusion, the per-`(τ, α)`
  envelope at `Limit.gevUpgradeRadius`. ⚠ Since R2 Stage C (2026-09-04,
  `MATH-MAIN-same-exponent`) it is read by `quadEstLicence_of_solution` **only**, and there only by
  `Limit.QuadEstLicence`'s two finiteness fields; it is stated at the single exponent `P.s` with a
  radius strictly above `lam P τ`, rather than at `P.sstar` with no radius relation.
  `regQuadLicence_of_solution` and `regQuadLicence_of_solution_of_conj` take **no** Gevrey
  hypothesis at all any more;
* **fibrewise measurability** is `Limit.RegProfileSolution.hmeas` through
  `Limit.aestronglyMeasurable_fibre_of_coeffMeasure` — the solution states it on `coeffMeasure` and
  every licence reads it on the velocity fibre;
* `ass:P08-R`'s square-summability and `MATH-P08-Wreal`'s conjugate symmetry stay hypotheses.

With this, `Limit.re_coeffPairing_regQuadMoment_decomp` (`eq:P08-decomp`) and
`Limit.sum_abs_re_pairing_regQuadMoment_le` (`eq:P08-main` at the true nonlinearity) are statements
about a constructed solution rather than about a vanishing field.

## Downstream users

None yet. The consumer is P22 Layer F's `GlobalData09` assembly, which feeds these into
`Limit.forcingPreQ_of_solution` alongside `Limit.habs_of_solution`, `Limit.hfinD_of_solution` and
`Limit.hbg_of_solution`.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the three surviving analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Compatibility notes

- **The Gevrey hypothesis is the per-`(τ, α)` existential shape**, with no uniformity in either.
  That is the weakest form that works and it is exactly what Layer A delivers, whose constant is
  `τ`-graded and admits no `τ`-uniform form (`DEC-P22-layerA-gevrey-constant-graded`).
- **`Set.Ici (0 : ℝ)` is inherited from the hypotheses, not needed by the mathematics.** The
  single-time content `Limit.regQuadLicence_of_gevBound` holds at every real `t`.
- **`hρ` is a pre-existing registered licence; `hcconj` is no longer one.** `hρ` is a hypothesis
  of `Limit.forcingPre_of_solution` and `Limit.forcingPreQ_of_solution` already, and `hWconj` is a
  hypothesis of the Layer-A existence theorem itself. `hcconj` was attributed to
  `MATH-P08-conjsym-open` until 2026-09-05 and is now **proved** at the constructed solution
  (clause 12 of `Limit.exists_regProfileSolution_globalData13_unconditional`); the hypothesis stays
  on `regQuadLicence_of_solution_of_conj` only because that helper is stated at an arbitrary
  `Limit.RegProfileSolution`. Do
  not file either again.
- **The solution's envelope family `Sb` is a binder**, not a fixed expression, so a consumer may
  pass `barrierHi …` or anything else; nothing here reads its shape.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** These are hypothesis discharges, carrying no label of their own.
- **`MATH-P22-quad-pairing-licences` is CLOSED by this landing** — its trigger names
  `Limit.regQuadLicence_of_solution` exactly.
- **`HYG-axioms-audit-hard-cap`** — not added to `Meta/AxiomsAudit.lean`.
