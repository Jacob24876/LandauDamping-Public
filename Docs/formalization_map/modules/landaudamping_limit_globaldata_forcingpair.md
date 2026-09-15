---
module_path: LandauDamping/Limit/GlobalData/ForcingPair.lean
import_path: LandauDamping.Limit.GlobalData.ForcingPair
namespace: LandauDamping
dependency_layer: Asymptotics
status: production
source: p09-energy-bootstrap-improvement
alignment:
  - label: eq:P09-E
    declaration: hG_of_solution
    status: partial
    divergence: "This is `(E)`'s FORCING SLOT, not `(E)` itself: `eq:P09-E` bounds
      `Q(t) + 2 int (-lambda-dot) D` by `Q(0) + 2 int (|Lambda| + |N|)`, and what this declaration
      proves is the pointwise step `Re sum_alpha <B v^alpha f, B R_eps>  <=  |Lambda| + |N'|` at
      the constructed solution, which is the hypothesis `Limit.energy_inequality_of_solution` takes
      to reach the integrated form. The nonlinear functional is `N'`, the pairing against
      `Limit.regQuadMoment` (`eq:reg-profile`'s own quadratic term), not the source's `N`, the
      pairing against the commutator spelling -- the two agree at multi-index range `{0}` and at a
      vanishing field and not otherwise (`DEC-P22-quadratic-forcing-constants`)."
tags:
  - landau-damping
  - p23
  - global-data
  - energy-inequality
  - pairing
  - licences
---

# `LandauDamping/Limit/GlobalData/ForcingPair.lean`

P23 **Layer J item J2(b)**: `(E)`'s forcing slot, discharged at the constructed solution, so that
`LandauDamping.GlobalData09.G` can be pinned at `Limit.forcingGQ`.

## Main theorems

- `pairingSplit_gevreyMul_regQuadMoment` — the quadratic row's `Limit.PairingSplit`, off
  `Limit.RegQuadLicence.hSplitO`.
- `pairingSplit_gevreyMul_regBg_of_solution` — the background row's, off
  `Limit.pairingSplit_gevreyMul_of_gevBound` at `Limit.gevBound_regBg`.
- `hG_of_solution` — **item J2(b)**: `Re Σ_{|α| ≤ ⌊m⌋} ⟪𝖡 f_ε(τ)_α, 𝖡 R_ε(τ, f_ε(τ))_α⟫ ≤ G^Q(τ)`
  on `Set.Ici 0`, at
  `G^Q = Limit.forcingGQ P ε W (fun s α => regBg ε W s (S.a s 0) (gradVCoeff S.f0 α)) S.a`.

## Mathematical role

`Limit.energy_inequality_of_solution` — `GlobalData09.energy`'s only supplier — takes its forcing
as a slot `hG`, and `Limit.re_pairing_regProfileRhs_le_forcingGQ` discharges it at
`G := Limit.forcingGQ …` **given two `Limit.PairingSplit` licences**, one per row of
`Limit.regProfileRhs = −regBg − regQuadMoment`. This module supplies both at a
`Limit.RegProfileSolution` and composes them. `energy_inequality_of_solution` is **not** edited.

## The two splits come from different places, and that is the content

- **The background row** goes through `Limit.pairingSplit_gevreyMul_of_gevBound`: a `PairingSplit`
  is free between two Gevrey-bounded, fibrewise-measurable data. `Limit.gevBound_regBg` bounds
  `regBg` off the solution's *polynomial* envelope together with the fixed equilibrium's gradient
  envelope (`Limit.gevBound_gradVCoeff_total` at `GD.hf0gev`), at radius `LandauDamping.lam P t` —
  admissible because `lam P t < P.lam1` on the forward half-line. The solution's own radius is
  whatever `hgevA` produces; the two need **not** agree, since
  `pairingSplit_gevreyMul_of_gevBound` takes one radius per slot. Fibrewise measurability is
  `Limit.aestronglyMeasurable_regBg` and `RegProfileSolution.hmeas`, both through
  `Limit.aestronglyMeasurable_fibre_of_coeffMeasure`.
- **The quadratic row is already a licence field.** `Limit.regQuadMoment ε W t a α` is by
  definition `Limit.sepsMoment` of the sheared family, i.e. the `Finset.Iic α` sum of
  `Limit.sepsMomentTerm`s (`Limit.sepsMoment_eq_finsetSum_term`, `rfl`), and
  `Limit.RegQuadLicence.hSplitO` is exactly the split of one such summand against the weighted
  datum. `Limit.gevreyMul_finsetSum` moves the weight inside and `Limit.PairingSplit.finsetSum`
  adds the splits up. **No new estimate and no fibrewise measurability of `regQuadMoment` is
  needed** — which matters, because that object's measurability costs the whole
  `Limit.ClosureTable` chain (`Limit.aestronglyMeasurable_shearDot_coeffMeasure` plus two
  summability slots per multi-index).

## ⚠ `hf0meas` is one of the four disclosed licences

`hf0meas : ∀ β, Measurable fun ξ => f0 β 0 ξ` — the fibrewise measurability of *every* equilibrium
velocity moment — appears here as a hypothesis, and it is not discharged anywhere.
`Limit.EquilibriumClass.hf0meas` supplies it at `β = 0` only, and
`MATH-P22-equilibrium-fibre-measurability` establishes by grep over both repositories that the
bridge from `Limit.IsVelocityMomentFamily` to fibrewise measurability does not exist. It travels
from here onto the headline as one of GATE P23-B branch (B-i)'s four
(`DEC-P23-headline-licences`).

## Interval and regime

`Set.Ici (0 : ℝ)` and the truncated range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`, which are the
structure's own; every `d`, every `0 < ε`, `0 ≤ q₀`, `ass:P00-potential` at `0 < C_W` and
`γ_W ≥ 1`.

## Page status: `production`, and why

`hgevA` and `henv` are conclusions of
`Limit.exists_regProfileSolution_globalData13_unconditional`; `hLic` is
`Limit.regQuadLicence_of_solution_of_conj`, landed at P22 Layer E; `hf0hom` is
`Limit.EquilibriumClass.hf0hom`. The one hypothesis with no producer is `hf0meas`, which is a
**registered** licence carried deliberately onto the headline rather than an unnoticed gap, and the
alignment row above is `proved` because the *statement* proved is the source's slot at full
strength — the licence is a hypothesis of it, disclosed on `Assembly.lean`'s and `Headline.lean`'s
`partial` rows where the headline is claimed.

## Downstream users

- `Limit.exists_globalData_of_classes` (`Limit/GlobalData/Assembly.lean`), which feeds
  `hG_of_solution` to `Limit.energy_inequality_of_solution` for `GlobalData09.energy`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; all three declarations are probed in
  `Meta/AxiomsAudit/GlobalData.lean`.
- **`MATH-P22-equilibrium-fibre-measurability` is not closed here** — `hf0meas` is carried, not
  built. See `DEC-P23-headline-licences`.

## R2 — the same-exponent datum migration (`MATH-MAIN-same-exponent`, closed 2026-09-04)

The background row's `PairingSplit` now goes through
`Limit.pairingSplit_gevreyMul_of_gevBound_sameExponent`
(`Limit/GlobalData/QuadPairingSameExponent.lean`), which asks a **radius gap over `lam P t`** in
each of its two slots instead of an exponent gap. The first slot's gap is the hypothesis `hlam1`,
strengthened from `0 < lam1` to `lam P t < lam1` and supplied by `Limit.gevWindowRadius P`; the
second slot's is built inside the proof at `lam2 = (lam P t + P.lam1)/2`, free because
`Limit.gevBound_gradVCoeff_total` admits **every** radius below `P.lam1` and
`LandauDamping.lam_lt_lam1` puts `lam P t` there. `hG_of_solution`'s `hgevA` moved with it.
