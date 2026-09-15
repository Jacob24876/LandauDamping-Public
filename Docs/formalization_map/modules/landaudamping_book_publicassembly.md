---
module_path: LandauDamping/Book/PublicAssembly.lean
import_path: LandauDamping.Book.PublicAssembly
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: thm_MV_public
    status: partial
    divergence: "R10's public assembly theorem. It asserts, of ONE function `F` and at
      `cleanLD.tex`'s own binders, three of `thm:MV`'s clauses: the initial datum
      `F(0) = f0 + h_in`, the everywhere physical Vlasov equation on `(0,T) x T^d x R^d`, and
      uniqueness among the epsilon-limit reconstructions over the same equilibrium. Narrower than
      `cleanLD.tex:105-154` on five recorded counts. (i) The exponent range is the OPEN
      `1/3 < s < 1` (locked decision 11). (ii) The moment order is `m > d + 4` (locked
      decision 13). (iii) A single horizon `T`, and the equation on the OPEN `(0,T)`, where the
      source asks for a solution classical on `[0,T)` for every `T > 0`
      (`MATH-R10-single-horizon`). (iv) Five hypothesis classes are carried and none discharged:
      the datum-side `Limit.MomentData`/`Limit.GevData`; the epsilon-uniform `RegClassResidual` and
      pairwise `Limit.RegEnergyInput` (`MATH-R8-epsilonlimitsetup-uniform-regclass`,
      `MATH-P15D-regclass-globaldata`); interval integrability of `regProfileRhs`; the two
      conjugate-reflection pins of `MATH-P08-Wreal`; and the uniqueness clause's own antecedent,
      coefficient-level a.e. agreement of two epsilon-limits, which is
      `MATH-R9-limit-class-membership` and is why uniqueness appears as an IMPLICATION rather than
      as an assertion. (v) THE STRUCTURAL ONE: `thm:MV`'s remaining two displays -- the field
      damping bound and the scattering rate -- are NOT conjuncts of this theorem. They stand at
      `Limit.public_field_damping` and `Limit.public_scattering_rate`, at two other carriers (the
      epsilon-REGULARIZED solution, and an unconstructed `Limit.ScatteringData`) that are not
      known to be the same object as this theorem's `F`; conjoining them would require either
      proving those identifications or hypothesising a conclusion. See the module docstring's
      clause table, and register entries `MATH-R10-comparator-carrier-gap` and
      `MATH-R6-scatteringdata-unconstructed`."
tags:
  - public-assembly
  - main-theorem
  - vlasov
  - landau-damping
  - disclosure
---

# R10 Stage 1 — the public assembly theorem

## Main theorems

- `thm_MV_public` — at `cleanLD.tex`'s own binders and carrying five open licence classes as explicit hypotheses: a function `F` with initial datum `f⁰ + h_in`, solving the physical Vlasov equation at every point of `(0,T) × 𝕋^d × ℝ^d`, and unique among the `ε`-limit reconstructions over the same equilibrium *given* coefficient-level a.e. uniqueness.

## Mathematical role

R10's headline. Composes `Limit.exists_publicVlasovSolution` with R9's landed transfer
`Limit.EpsilonLimitEquationSetup.classicalSolution_eq_of_ae_eq`, which is what turns coefficient
uniqueness into `thm:MV`'s *"there exists a unique function `F`"*.

### The clause table, and why one clause is still not a conjunct

`thm:MV` asserts four clauses of **one** `F`. As of R10's field-damping packet (2026-09-06) they
live at **two** carriers, not three.

* Existence, the initial trace, the PDE **and the field bound** hold at the `ε → 0` limit's
  classical reconstruction. The field half is
  `Limit.exists_publicVlasovSolution_fieldDamping` (`Book/PublicAssembly/FieldDamping.lean`),
  which proves the display at `Limit.bareFieldCoeff W (D.limitCoeffRep t)` — the Fourier side of
  the very `Limit.physicalField` the Vlasov clause names — of the same `D`. That closed carrier (b)
  of `MATH-R10-comparator-carrier-gap`: the constants are bound before the scale
  (`Limit.ptwise_density_and_field_bound_uniform_of_classes`), one family carries both the bundle
  and the limit (`Limit.exists_regProfileFamily_globalData_of_classes`), and the passage is Fatou
  (`Limit.EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform`). `Limit.public_field_damping`
  remains as the fixed-`ε` reading and is unchanged.
* The scattering rate still holds only at an arbitrary `Limit.ScatteringData`, inhabited here only
  by the all-zero family. That is carrier (c), attempted 2026-09-06 and found to carry six further
  blockers, and it is the whole reason the four clauses are still not conjoined.

`Limit.exists_publicVlasovSolution_fieldDamping` is a **sibling** of `Limit.thm_MV_public`, not a
replacement: it carries four further licences (`Limit.InitialClass`, the all-order equilibrium
fibre measurability, the two scale-dependent licences of `DEC-P23-headline-licences`, and the
`eq:P13-eps0` non-vacuity `0 < Limit.publicEps1 …`). Folding them into the headline is a decision
for the headline's owner. **Anyone quoting this project's headline owes the reader that table.**

### Why the type still names `LDParameters`

Every carried licence is a predicate on an `LDParameters d`; a theorem that carries them cannot
avoid naming one. The public binders are nonetheless all of `thm:MV`'s, and `hP` is an *equation*
pinning the parameter bundle to a closed form in those binders, so no internal quantity is free.
When the licences close, `hP` and they go away together and the type becomes purely public — that
is the exact shape of the remaining debt.

## Downstream users

None yet. `LandauDamping/Book/MainResults.lean` deliberately carries no `main_` alias for this
theorem, on the `P08`/`P07` precedent recorded there: the public surface is for results a consumer
could cite without a table of caveats, and this is not yet one.

## Compatibility notes

`Limit.thm_MV_public`'s conclusion is an `∃ S, ∀ M, … → ∃ D, …`, mirroring
`Limit.exists_epsilonLimitEquationSetup_of_classes`: the licences are asked at the returned scale
family, inside the existential, so they cannot be met by choosing a convenient family.

## Deferred tasks

- **The four clauses are not yet clauses of one `F`** — three of them now are
  (`Limit.exists_publicVlasovSolution_fieldDamping`), and the scattering clause is the survivor.
  Register entry `MATH-R10-comparator-carrier-gap`, carrier (c), plus the standing
  `MATH-R6-scatteringdata-unconstructed`.
- **Uniqueness is an implication.** Register entry `MATH-R9-limit-class-membership`.
- **One horizon, not every `T > 0`.** Register entry `MATH-R10-single-horizon`.
- **No `#print axioms` line in `Meta/AxiomsAudit/`.** Following the precedent of R1's own
  `Limit.publicLDParameters`/`Limit.publicEquilibriumClass`, which are likewise unaudited: the
  audit tracks the `main_`-aliased public surface, and this theorem deliberately has no alias yet.
  The line goes in together with the alias.
- **No `main_` alias.** When the clause table collapses to one carrier and the licences close,
  `Book/MainResults.lean` gains `main_thm_MV_public` and its bullet; until then adding one would
  advertise a headline the table contradicts.

## R11 note (2026-09-11) -- superseded by `Limit.thm_MV_public_global`

The clause table in this module's docstring is kept as the record of how the four clauses came to
be separated, but it is no longer the state of the assembly.
`Limit.thm_MV_public_global` (`Book/PublicAssembly/GlobalFourClause.lean`) asserts all four
clauses of `thm:MV` about **one** coefficient carrier, at
`Limit.exists_publicGlobalVlasovSolution`'s binder list character for character and under its
single antecedent, with no horizon binder. `MATH-R10-comparator-carrier-gap`,
`MATH-R10-global-public-clause-count`, `MATH-R10-global-scatteringdata` and
`MATH-R6-scatteringdata-unconstructed` are all closed.

`Limit.thm_MV_public` is retained as the fixed-horizon reading and is unchanged.
