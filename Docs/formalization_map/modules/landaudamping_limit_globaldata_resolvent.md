---
module_path: LandauDamping/Limit/GlobalData/Resolvent.lean
import_path: LandauDamping.Limit.GlobalData.Resolvent
namespace: LandauDamping, Volterra.Resolvent
dependency_layer: HarmonicAnalysis
status: partial
source: p10a-resolvent-perturbative
alignment:
  - label: thm:P10a-existence
    declaration: resolvent_fields_of_equilibriumClass
    status: partial
    divergence: "Inherits `thm_P10a_existence`'s own added hypothesis `Measurable f0hat` -- here
      the class field `Limit.EquilibriumClass.hf0meas` -- which the source leaves implicit in
      writing its convolution integrals. The OTHER half of `resolvent_of_equilibriumClass`'s
      recorded divergence, its conclusion being stated at `Volterra.Resolvent.kernP10 W EC.f0hat`
      rather than at `Density.Kern W EC.f0hat`, is discharged here by `kernP10_eq_Kern` and is
      gone. `0 < gammaRes C_W EC.C_f0 EC.lam0` is not restated in the conclusion because
      `GlobalData13` does not carry it as a field; it is
      `Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hC_f0.le EC.hstar` at any time."
tags:
  - landau-damping
  - p22
  - global-data
  - volterra
  - resolvent
  - cast-bridge
---

# `LandauDamping/Limit/GlobalData/Resolvent.lean`

P22 **Layer E items E1–E2**: `LandauDamping.GlobalData13`'s three resolvent hypotheses — `hres`,
`hRmeas`, `hid` — produced from `Limit.EquilibriumClass` alone, with the structure's two resolvent
constants pinned to `eq:P10a-CRgamma`.

## Main theorems

- `kernP10_eq_Kern` — **E1, the cast bridge** (in `Volterra.Resolvent`):
  `kernP10 W f̂⁰ t k = Density.Kern W f̂⁰ t k`, pointwise.
- `kernP10_eq_Kern'` — the same identity at the level of functions, which is what a rewrite inside
  `ResIdent` (a predicate on the kernel *as a function*) needs.
- `resolvent_fields_of_equilibriumClass` — **E2** (in `LandauDamping.Limit`): `∃ Res`, measurable
  mode by mode, with `ResDecay Res (kappa0 C_W C_f0 lam0) (gammaRes C_W C_f0 lam0)` and
  `ResIdent (Density.Kern W EC.f0hat) Res`.

## Mathematical role

`GlobalData13` asks for a Volterra resolvent in three fields:

```
hres   : Volterra.Resolvent.ResDecay Res C_R gamma
hRmeas : ∀ k, Measurable fun t => Res t k
hid    : Volterra.Resolvent.ResIdent (Density.Kern W f0hat) Res
```

`Limit.resolvent_of_equilibriumClass` (`Limit/Admissible.lean`) already produced a resolvent from
`EquilibriumClass` — that is `thm:P10a-existence` at the class — but it states its identity clause
at `Volterra.Resolvent.kernP10 W EC.f0hat`, and `GlobalData13.hid` wants `Density.Kern W f0hat`.
This module closes that gap and hands the three fields over in the structure's own shape.

## E1 is one cast, and that is the entire content

```
kernP10 W f̂⁰ t k = −(t : ℂ) · ((|k| : ℝ) : ℂ)²  · Ŵ(k) · f̂⁰(t • k)      (Perturbative/Kernel.lean)
Kern    W f̂⁰ t k = −(t : ℂ) · ((|k|² : ℝ) : ℂ)  · Ŵ(k) · f̂⁰(t • k)      (Gevrey/Density/Repair.lean)
```

Identical mathematics; the two definitions differ only in whether `|k|²` is squared in `ℝ` and
then coerced, or coerced and then squared in `ℂ`. `Complex.ofReal_pow` after the two `_def` lemmas
is the whole proof, and the result is `rfl` after that rewrite.

## Why a `Volterra.Resolvent` lemma lives at the `Limit` layer

`kernP10_eq_Kern` is named for its subject and therefore sits in `Volterra.Resolvent`, but it
cannot live in a file under `LandauDamping/Volterra/`: `Density.Kern` is declared in
`LandauDamping/Gevrey/Density/Repair.lean`, and `Gevrey/Density/` already depends on
`Volterra/Resolvent/Scalars.lean` (through `Density/Splitting.lean` and through
`Base/GevreySymbol/GaussAbsorption.lean`). An import in the other direction would invert the
repository's dependency layering. The bridge therefore sits at the first layer that legitimately
sees both trees, which is where its only consumer — P22's `GlobalData13` assembly — lives anyway.
The front matter declares both namespaces for exactly this reason.

## What the constants are pinned to

```
C_R   := Volterra.Resolvent.kappa0   C_W EC.C_f0 EC.lam0 = 2·C_W·C_{f⁰}/(e·λ₀)
gamma := Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0 = λ₀/2 − 2·C_W·C_{f⁰}/(e·λ₀)
```

i.e. `eq:P10a-CRgamma` verbatim. Positivity of `gamma` is *not* a conjunct of the conclusion,
because `GlobalData13` does not carry it as a field: it is
`Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hC_f0.le EC.hstar`, available at any time from the
class's own threshold field `hstar` (`eq:P10a-star`). Dropping it from the statement keeps the
theorem exactly the field list it claims to supply, in the same spirit as
`Limit.globalData13_equilibrium_fields`.

## Interval and regime

Nothing here is time-localized. `ResDecay` is a bound at every `0 ≤ t`, `ResIdent` is an a.e.
identity on `Set.Ioi 0`, and both are quantified over every nonzero mode `k`. The constants depend
only on the fixed data `(C_W, C_{f⁰}, λ₀)` — properties of the *background* equilibrium, unrelated
to the bootstrap's time-dependent Gevrey radius `lam P t` (`rem:P10a-not-new`); nothing in this
module takes an `LDParameters d` argument except as the carrier of `EquilibriumClass`.

## Compatibility notes

- **`ResIdent` takes the kernel as a function**, so the pointwise `kernP10_eq_Kern` is not directly
  a rewrite target; `kernP10_eq_Kern'` (`funext`) is the form E2 uses.
- **`hgam : 1 ≤ gamma` is the potential's decay exponent `γ_W`, not the resolvent's decay rate.**
  The two `gamma`s in this file's statement are different objects and are deliberately never
  brought into the same expression: the hypothesis binder is `ass:P00-potential`'s exponent, and
  the resolvent's rate is the *defined* `Volterra.Resolvent.gammaRes`.
- **The measurability clause is stated at every `k`, including `k = 0`**, matching
  `resolvent_of_equilibriumClass` and `GlobalData13.hRmeas`; `ResDecay`/`ResIdent` are both
  vacuous at the zero mode.

## Downstream users

None yet. The consumer is P22 Layer F's `GlobalData13` assembly, which will read `hRmeas`, `hres`
and `hid` off this one existential, together with Layer E3–E7's Volterra fields.

**UPDATED at the P23 Layer J landing (2026-08-30).** This section's "none yet" is no longer
true: `Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`),
`Limit.exists_globalData_of_classes` (`.../Assembly.lean`) and
`Limit.global_bound_of_classes` (`.../Headline.lean`) are live consumers of this module,
directly or through one hop. `thm:P14-main` now holds at a constructed solution with no
`GlobalData` hypothesis; what it still carries is the four analytic licences of
`DEC-P23-headline-licences` and the fixed regularization parameter.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; all three declarations carry `#print axioms` probes in
  `LandauDamping/Meta/AxiomsAudit.lean`.
- **`MATH-P10a-downstream-unconditional` is NARROWED by this landing, not closed.** The entry has
  two clauses. Its 2026-08-22 addendum — that `resolvent_of_equilibriumClass` "deliberately stops
  short of the `Density.Kern` cast bridge ... and the bridge is still owed" — is discharged here.
  Its original clause is untouched: *every* landed P10–P15 theorem that takes `ass:P10-resolvent`
  as a hypothesis still quantifies over an abstract `Res` with `hRd`/`hRi` — `reduction`,
  `reduction_Rho_eps`, the `Bound.lean` transfer chain, and `thm:P14-main`. E1/E2 add a *producer*,
  not a rewiring, so the entry's trigger (a headline restated without a resolvent hypothesis) has
  not fired.
- **The page is `partial` because of the inherited `Measurable f0hat`**, not because anything is
  incomplete. Every declaration is fully proved. The added hypothesis is `EquilibriumClass`'s own
  field `hf0meas`, disclosed on `landaudamping_limit_admissible.md` since P19, and the source
  leaves it implicit rather than stating it.
- **The blueprint prices E2 `faithfulness: exact`; the row landed is `partial`.** Recorded rather
  than absorbed: `exact` would contradict the sibling row on
  `landaudamping_limit_admissible.md`, which is `partial` for two reasons of which E1 removes only
  one.
- **`HYG-axioms-audit-hard-cap` and `HYG-all-lean-hard-cap` are both restated by this landing**
  (+14 and +9 lines respectively), per each entry's own convention that a pass records its
  contribution rather than absorbing it.
