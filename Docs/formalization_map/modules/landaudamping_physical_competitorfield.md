---
module_path: LandauDamping/Physical/CompetitorField.lean
import_path: LandauDamping.Physical.CompetitorField
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - fourier-analysis
  - electric-field
  - uniqueness
  - physical-side
  - normalization
---

# The competitor's electric field

## Main theorems

- `boxCoeff_add_of_integrable`, `boxCoeff_add_const_of_ne` — `Limit.boxCoeff` is additive on
  functions integrable on the box, and adding a constant does not change a nonzero mode.
- `massOneCoeff_physicalDensity` — **`Limit.bareTrace b t k` IS the mass-one Fourier coefficient of
  the density `b` represents.** `Limit.physicalDensity` is a synthesis against the unnormalized
  character, so reading its coefficients off is orthogonality (`Limit.boxCoeff_fourierMode`) and an
  `ℓ¹` interchange. This is the sentence at the centre of
  `MATH-R10-competitor-field-mode-normalization`'s closure, in Lean rather than in prose.
- `massOneCoeff_competitorDensity` — **the density identity**: off the zero mode, the mass-one
  Fourier coefficient of the competitor's own density `ρ(t,·) − n₀` is
  `Limit.bareTrace (physCompetitorFamily (physProfile f⁰ F t) 0) t k`.
- `physFieldOfDensity_competitor` — **the field identification**: the competitor's own electric
  field, as `Limit.PhysicalCompetitor.hpde` spells it, *is* `Limit.physicalField W b t` at the
  competitor's own coefficient family.

## Mathematical role

`hpde` states the Vlasov equation with the field spelled `Limit.physFieldOfDensity W ρ` — the
lattice synthesis of `−i k_j Ŵ(k)·ρ̂(k)` against the competitor's own physical density. The
coefficient machinery states it as `Limit.physicalField W b t`. This module identifies the two, and
it is the step that turns `hpde` into an equation the coefficient layer can read.

**Off the zero mode.** `Limit.physFieldOfDensity_eq_physicalField_of_ne` asks the coefficient
identification only for `k ≠ 0`, because the field symbol carries the factor `k_j` and the zero
mode's term vanishes in both series. That is what makes the identification true at all: the
competitor's `∫F` differs from the profile's `∫(F − f⁰)` by the constant `∫f⁰`, and from `ρ − n₀`
by `n₀` — both of which live on the zero mode alone (`Limit.boxCoeff_const_of_ne`).

**Off the zero mode, the density is the profile's velocity integral.** `F(t,y,w) − f⁰(w)` *is*
`Limit.physProfile f⁰ F t (y − t·w) w`, pointwise, so blueprint item 19.15
(`Limit.boxCoeff_velocityIntegral_shear`) reads its box coefficient on the characteristic line
`η = t·k`. The `ν_d` that separates `boxCoeff` from the mass-one coefficient is exactly the one
`Limit.physCompetitorFamily_zero` carries — the placement that closed
`MATH-R10-competitor-field-mode-normalization`.

**Why a.e. and not pointwise.** `∫F = ∫(F − f⁰) + ∫f⁰` needs the fibre `w ↦ F(t,y,w)` integrable,
which the class supplies for almost every position, not for every one — a fibrewise statement at
every `x` would need the position sup embedding GATE U4-a declined. Since `Limit.boxCoeff` is an
integral in the position variable, a.e. is all that is needed (`Limit.boxCoeff_congr_ae`), and the
integrability of the marginal the additivity step wants is Fubini
(`Integrable.integral_prod_left`), not continuity. An earlier draft asked for continuity and was
wrong for a reason worth recording: the splitting `∫(F − f⁰) = ∫F − ∫f⁰` is **false** at a position
where the fibre is not integrable (the left side is the junk `0`, the right side is `−∫f⁰`), so it
cannot be a `funext` identity.

## Interval and regime

Every `d`, every `t` in the closed horizon `[0,T]`, every mode `k ≠ 0`, every `x` and component
`j`; the class orders with `d < 2L`. No smallness, no Gevrey, no `ε`.

## Downstream users

`LandauDamping/Physical/CompetitorFieldSummable.lean` and Layer D's equation (blueprint items
19.26–19.30).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
