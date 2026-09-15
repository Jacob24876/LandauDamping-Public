---
module_path: LandauDamping/Book/PublicAssembly/Clauses.lean
import_path: LandauDamping.Book.PublicAssembly.Clauses
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: public_scattering_rate
    status: partial
    divergence: "`thm:MV`'s scattering display (`cleanLD.tex:150-153`) at the source's own binders
      and at its printed rate `exp(-((lam1-lam2)/10) <t>^s)`, over the source's own moment range
      `|alpha| <= m-1` and at the source's own radius `lam2` and exponent `s`. The radius-budget
      hypothesis `hbudget` of `Limit.weighted_scattering_rate` -- all that
      `MATH-R6-unweighted-decay` still recorded as open on the scattering half -- is DISCHARGED
      here rather than carried, because R1's witness `lam_inf = (lam1+9 lam2)/10` meets it with
      equality. Narrower than the source in that it is conditional on
      `SD : Limit.ScatteringData`, a bundle no declaration in this repository constructs except the
      all-zero witness `Limit.scatteringData_zero` (`MATH-R6-scatteringdata-unconstructed`), so it
      is an implication about an arbitrary member of that class rather than a statement about the
      solution this project builds; and on the narrowed exponent range `s in (1/3,1)` and
      strengthened moment order `m > d+4` of locked decisions 11 and 13. The constant `C` is bound
      after the bundle, hence after the smallness scale `eps_0`, where the source binds it before;
      `Limit.public_scattering_rate_at` is the same display with `C` displayed as
      `Limit.publicScatConst`, which is what `Limit.thm_MV_public_global` uses to bind it before
      the datum. Both forms carry the two non-vacuity pins added at the R11 audit -- `g_infinity`
      has finite Gevrey functional at `(lam2,s)` with norm at most `2 K_E eps_0`, and the
      displayed difference has finite functional -- without which the display is satisfied by an
      arbitrary `L^2` profile with no Gevrey decay, because `gevL2Norm` reads `ENNReal.toReal`'s
      junk value `0` at an infinite functional."
  - label: thm:MV
    declaration: public_scattering_rate_at
    status: partial
    divergence: "`public_scattering_rate`'s statement with the constant DISPLAYED as
      `Limit.publicScatConst d P C_W KRho KEner CDuh (m-1)` rather than existentially bound, which
      is what lets a consumer bind it before the datum and before the smallness scale as `thm:MV`
      does; `Limit.thm_MV_public_global` uses this form for exactly that. Every narrowing of
      `public_scattering_rate` travels unchanged -- conditional on `SD : Limit.ScatteringData`,
      narrowed exponent range `s in (1/3,1)`, strengthened moment order `m > d+4` -- and the two
      non-vacuity pins on `g_infinity` and on the displayed difference travel with it. Displaying
      the constant is neither stronger nor weaker than binding it; it is the same statement with
      the witness named."
  - label: thm:MV
    declaration: public_field_damping
    status: partial
    divergence: "`thm:MV`'s Landau-damping display for the electric field (`cleanLD.tex:146-148`)
      at the source's own binders, at the source's own `lam2` and `s`, and at a
      velocity-moment family and density the theorem EXHIBITS and pins (datum at every order, the
      `eq:reg-profile` derivative clause, and the density as the family's own regularized trace),
      so the all-zero family does not satisfy the conclusion. Every disclosure of
      `Limit.ptwise_density_and_field_bound_of_classes` travels here unchanged and is what makes
      the row `partial`: the remaining analytic input `hf0meas` of
      `DEC-P23-headline-licences` are carried as hypotheses and discharged nowhere; the four
      admissible classes are carried; the conclusion holds for ALMOST EVERY `t in (0,T]` where the
      source states every `t`, because the constructed solution's Volterra identity is itself only
      an almost-everywhere statement; and -- the structural one -- this is the epsilon-REGULARIZED
      solution at a fixed `eps > 0`, not the `eps -> 0` limit whose classical reconstruction
      `Book/PublicAssembly/Existence.lean` produces, so it is not yet a statement about `thm:MV`'s
      own `F`. QUANTIFIER ORDER: `eps_*` and `K_F` are existentially bound in the CONCLUSION,
      after the datum binder `f_in` and its `MomentData`/`GevData`, where the source chooses them
      from the fixed parameters and the analytic bounds for `f^0` alone -- i.e. before `h_in`
      (locked decision 4; `AGENTS.md`'s constants-uniform-by-type rule). The witnesses do not in
      fact read the datum, but the statement does not say so. An earlier revision of this row and
      of the theorem's docstring claimed the order matched the source; it did not. Fixed at the
      statement level in `Limit.thm_MV_public_global`; residual for this chain recorded as
      `DEC-R11-fieldclause-constant-order`."
tags:
  - public-assembly
  - landau-damping
  - scattering
  - field-bound
  - disclosure
---

# R10 Stage 1b — `thm:MV`'s field and scattering displays, at `thm:MV`'s own binders

## Main definitions

- `publicScatConst` — the scattering display's constant, `scatDecayConst + #{|α| ≤ N}·4K_E`, named so a consumer can bind it before the datum and before the smallness scale.

## Main theorems

- `publicScatConst_nonneg` — nonnegativity of that constant from the bundle's own sign hypotheses.
- `public_scattering_rate_at` — the scattering display at the named constant, with the two non-vacuity pins on `g_∞` and on the displayed difference.
- `public_scattering_rate` — `∑_{|α|≤m−1}‖e^{λ₂⟨∇_{z,v}⟩^s}(v^α(g(t)−g_∞))‖_{L²} ≤ Cε₀e^{−((λ₁−λ₂)/10)⟨t⟩^s}` for every `t ≥ 0`, at the printed exponent, with the radius-budget hypothesis discharged at R1's public parameters.
- `public_field_damping` — `∑_{k≠0}e^{2λ₂⟨k,tk⟩^s}E(k)² ≤ K_Fε₀²` for almost every `t ∈ (0,T]`, uniformly in `t`, at an exhibited and pinned solution of `eq:reg-profile`.

## Mathematical role

Reads the two landed estimates behind `thm:MV`'s last two displays at R1's public witness
`Limit.publicLDParameters`, where all four of their parameter-side hypotheses (`hq`, `has`,
`hathr`, `hbudget`) discharge, so the displays appear with only `thm:MV`'s own parameters.

### The scattering exponent becomes unconditional

`Limit.weighted_scattering_rate` gives the printed exponent `(λ₁−λ₂)/10` under the radius
comparison `scatDecayRate P ≤ λ_∞`, which is all that `MATH-R6-unweighted-decay` still records as
open on the scattering half. At the public parameters that comparison is a theorem
(`Limit.publicLDParameters_scatDecayRate_le_lamInf`), not a hypothesis: R1 chose
`λ_∞ := (λ₁+9λ₂)/10`, meeting it with equality.

## Downstream users

`LandauDamping/Book/PublicAssembly.lean` (as the two clauses standing beside the assembly theorem,
deliberately not conjoined into it).

## Compatibility notes

Neither theorem is about the same object as `Limit.thm_MV_public`'s `F`. The scattering rate is
about an arbitrary `Limit.ScatteringData`; the field bound is about the `ε`-regularized solution.
`Book/PublicAssembly.lean`'s clause table is the record of that, and anyone quoting either clause
owes the reader it.

## Deferred tasks

The legacy `SmallData` premise is preserved. `InitialClassAt.hlamhi` transports it at the same
budget to the class radius required by the migrated pointwise field supplier.

- **CLOSED 2026-09-06 — the field bound does pass to the `ε → 0` limit**, but not in *this*
  theorem. `Limit.public_field_damping` is unchanged and is still the fixed-`ε` reading: it
  produces `K_F` after `ε` is fixed, and that is exactly why it does not pass to the limit. The
  limit version is `Limit.exists_publicVlasovSolution_fieldDamping`
  (`Book/PublicAssembly/FieldDamping.lean`), which binds the constants before the scale
  (`Limit.ptwise_density_and_field_bound_uniform_of_classes`), carries one family for both the
  bundle and the limit (`Limit.exists_regProfileFamily_globalData_of_classes`), and passes by
  Fatou (`Limit.EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform`). Carrier (b) of
  `MATH-R10-comparator-carrier-gap` is closed; that entry now stands on carrier (c) alone.
- **`Limit.ScatteringData` is still unconstructed at the project's own solution.** Register entry
  `MATH-R6-scatteringdata-unconstructed`, unchanged by this module. (It *is* constructed at the
  `eps`-limit carrier since 2026-09-11 by `Limit.GlobalEquationFamily.globalScatteringData`; here
  the bundle is deliberately arbitrary.)
- **`Limit.public_field_damping`'s constant/threshold quantifier order is not the source's**, and
  the repair reaches into the `ptwise_density_*` producers. Register entry
  `DEC-R11-fieldclause-constant-order`, filed 2026-09-11.
