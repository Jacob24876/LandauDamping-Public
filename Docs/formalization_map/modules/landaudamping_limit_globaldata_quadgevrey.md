---
module_path: LandauDamping/Limit/GlobalData/QuadGevrey.lean
import_path: LandauDamping.Limit.GlobalData.QuadGevrey
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - gevrey
  - envelope
  - leibniz
---

# `LandauDamping/Limit/GlobalData/QuadGevrey.lean`

P22 **Layer E part 4** — a Gevrey envelope for every coefficient field the two licence bundles
name.

## Main theorems

- `gevBound_bracket_mul` — a multiplier growing at most like the mixed bracket costs **half** the
  Gevrey radius.
- `envBound_zero_of_gevBound`, `gevBound_zero_of_envBound_zero` — the two bridges between a Gevrey
  envelope and a polynomial order-`0` one.
- `gevBound_dtMul` — the streaming multiplication, at half the radius.
- `gevBound_dtMoment_uniform` — `Limit.dtMoment`'s bracket, at a constant **uniform in the
  component `j`**.
- `gevBound_shearMulCoeff_bracket_of_support` — a shear at a bracket-growing outer multiplier.
- `gevBound_sepsMoment_of_envZero` — `Limit.sepsMoment` at every radius, from a polynomial
  order-`0` envelope alone.
- `gevBound_sepsMomentTerm_of_gevBound` — one `S_ε` Leibniz summand at a Gevrey-bounded datum.
- `gevBound_shearDot_dtMoment`, `gevBound_shearMulCoeff_dtSymbol`, `gevBound_momentDropTerm` — the
  three shears `eq:P08-leibniz` produces.

## Mathematical role

`Limit.RegQuadLicence` and `Limit.QuadEstLicence` between them name eight distinct coefficient
fields; `Limit/GlobalData/QuadPairing.lean` turns a Gevrey envelope on *both* slots of a pairing
into the licence, and this module supplies the envelope for each of the eight.

Every object here is built from `Limit.sepsMoment ε a`, which by the landed
`Limit.gevBound_sepsMoment` carries a Gevrey envelope at **every** radius `λ ≥ 0` from nothing but a
*polynomial* order-`0` envelope on the data family — the retained half-Gaussian of `S_ε` pays for
the Gevrey weight. The only thing that does not fit is `Nonlinear.dtSymbol`, which grows like
`⟨k,η⟩`. `gevBound_bracket_mul` absorbs it:

    e^{λ⟨X⟩^{s}}·‖μ·ĉ‖ ≤ K·(⟨X⟩e^{−λ⟨X⟩^{s}})·(e^{2λ⟨X⟩^{s}}‖ĉ‖) ≤ K·A(λ,s)·G ,

an envelope at radius `2λ` becoming one at radius `λ` with `A = Limit.polyGevAbsorbConst 1 λ s` the
sharp constant. Because `sepsMoment`'s radius is free, halving it costs nothing.

## Downstream users

`Limit/GlobalData/{QuadForcing,QuadEst}.lean`.

## Compatibility notes

- **`gevBound_dtMoment_uniform` is `∃ G, ∀ j`, not `∀ j, ∃ G`, and that is load-bearing.**
  `Limit.gevBound_shearDot_of_support` shears all `d` components against **one** constant, so with
  the binders the other way round it does not apply at all. The `j`-uniform constant is built by
  dominating the `j`-th drop constant by the whole sum `Σ_i (β i)·G_i`, legitimate because every
  `G_i` is nonnegative (`Limit.GevBound.nonneg`). This is `AGENTS.md`'s constants-uniform-by-type
  rule doing real work.
- **`gevBound_shearMulCoeff_bracket_of_support` cannot be obtained by composing
  `gevBound_shearMulCoeff_of_support` with `gevBound_bracket_mul`.** The multiplier sits at the
  *outer* frequency while the shift acts on the datum, so the absorption has to happen inside the
  `ℓ`-sum, against the shifted envelope at radius `2λ`.
- **The horizon is `T := |t|` at every call site**, so no sign or size condition on the time
  survives into Layer E's conclusions.
- **`0 < P.sstar ≤ 1`** is what makes `s := P.sstar` admissible in both the shear shift and the
  Gaussian-versus-Gevrey trade; it comes from `P.hs_lo`, `P.hs` and `P.hsstar`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** No declaration formalizes a displayed statement; `eq:P08-leibniz`'s own
  row sits on `landaudamping_limit_forcing_quaddecomp.md`.
- **`HYG-axioms-audit-hard-cap`** — not added to `Meta/AxiomsAudit.lean`.
