---
module_path: LandauDamping/Book/PublicAssembly/GlobalFourClause.lean
import_path: LandauDamping.Book.PublicAssembly.GlobalFourClause
namespace: LandauDamping
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: thm_MV_public_global
    status: partial
    divergence: "The coefficient-datum boundary (`f^in` is a coefficient family, not a physical
      `h_in`); the class residual, asked at the returned family inside the existential; the
      uniqueness clause as an implication whose antecedent is `MATH-R9-limit-class-membership`;
      the scattering clause's carrier, which is the `eps`-limit's pointwise velocity moments on the
      retained pointwise range and its `L^2`-selected moments above it; the scattering constant,
      which additionally depends on the class residual's own licence constant `M`; the
      scattering profile `g_infinity`, bound after the smallness scale `eps_0` where the source
      binds it before; both quantitative clauses require a positive budget although the source's
      exact norm can be zero (`MATH-R12-zero-smallness-source`); and higher equilibrium norms
      used by the construction constants, whose
      control by the displayed source bounds remains open
      (`MATH-R12-equilibrium-constant-uniformity`). It also inherits every disclosure of
      `Limit.exists_publicGlobalVlasovSolution`: clause 1 asserts differentiability and the
      equation rather than the source's full classical-solution package (`rho = int F dv` existing
      and continuous, `n_0` constant -- `MATH-MAIN-classical-reconstruction`,
      `MATH-R8-velocity-integrability`), and clause 2's uniqueness class is `Limit.UnregClass`,
      not the source's `C_t H^k_l`, whose `k` and `l` do not appear
      (`MATH-R10-physical-class-order`)."
tags:
  - landau-damping
  - r11
  - public-assembly
  - global-carrier
  - main-theorem
---

# `LandauDamping/Book/PublicAssembly/GlobalFourClause.lean`

R11 **Part C**, the deliverable of the packet: **one theorem** asserting all four clauses of
`cleanLD.tex`'s `thm:MV` about one and the same coefficient carrier.

## Main definitions

- `publicTraceOrder` — the pointwise trace budget the assembly instantiates at, the least integer
  above `d/2`.

## Main theorems

- `publicTraceOrder_spec` — `d < 2 * publicTraceOrder d`.
- `thm_MV_public_global` — `thm:MV`, all four clauses, one solution.

## Mathematical role

`MATH-R10-comparator-carrier-gap` recorded that the four clauses were proved at four different
`Classical.choose` witnesses, so no two of them were about the same solution. The repair is
**structural, not analytic**: every constructor now has a family-taking core
(`Limit.exists_globalEquationFamily_of_family`,
`Limit.GlobalEquationFamily.gevreyFieldDamping_global`,
`Limit.GlobalEquationFamily.unique_against_unregClass_global`,
`Limit.GlobalEquationFamily.globalScatteringData`), and this theorem supplies all of them with the
family of `Limit.exists_uniform_fieldCoeff_bound_of_classes` -- the one that also carries P14's
bundle.

## The antecedent list did not grow; it shrank

The R11 blueprint's GATE C asked whether to carry `Limit.thm_MV_public`'s three antecedents or
`Limit.exists_publicGlobalVlasovSolution`'s one. Neither was necessary in the end: the energy
input and the `regProfileRhs` interval-integrability licence are theorems of the returned family's
own window-uniform Gevrey envelope, which is now exported, so **one** antecedent carries all four
clauses.

## The constants are bound before the datum (R11 audit repair, 2026-09-11)

`thm:MV` chooses `eps_*` and `C` from the fixed parameters and the displayed analytic bounds for
`f^0`, i.e. **before** `h_in` -- locked decision 4 of
`_formalization/main_theorem_repairs_handoff.md`, and `AGENTS.md`'s non-negotiable *constants
uniform-by-type* rule. The first landing of this theorem bound `K_F`, `eps_*` and the scattering
constant **after** the datum binder `f_in`, which as a matter of what the statement says left them
free to grow with the datum and so left the field and scattering clauses satisfiable per datum.
They are now existentially bound first, together with `C_G`, and the datum block (`f_in`, its
`MomentData`/`GevData`, the conjugate-reflection pin and the `L^2` bound) is quantified inside the
conclusion behind them. This is strictly stronger than the binder form -- `exists C, forall x`
implies `forall x, exists C` -- so no hypothesis grew. The fixed-horizon siblings still have the
old order; see `_formalization/deferrals.yaml#DEC-R11-fieldclause-constant-order`.

## The two vacuity guards (R11 audit repair, 2026-09-11)

The audit found clause 4 **vacuous as first landed**: `gevL2Norm` is `Real.sqrt` of an
`ENNReal.toReal`, so it reads the junk value `0` at a field whose Gevrey functional is infinite,
and the clause bound only `sum gevL2Norm lam2 s (g(t) - g_infinity)` with `g_infinity` an
arbitrary `L^2` profile. The clause now additionally pins `g_infinity` into
`e^{lam2 <grad>^s} L^2` with norm at most `C_G eps_0`, and pins the displayed difference finite at
every retained index and every `t >= 0`, so the display bounds an actual norm. Clause 2 likewise
gained the physical-solution conjunct
`Limit.GlobalEquationFamily.globalClassicalSolution_eq_of_ae_eq` -- coefficient-level a.e.
agreement forces the two classical solutions to be equal -- which the fixed-horizon
`Limit.thm_MV_public` has carried since R9 and which makes "unique `F`" a statement about `F`.

## The two clause-local antecedents are source hypotheses

The field clause is guarded by `SourceSmallData` at the datum and a scale threshold, exactly as
`thm:MV` guards it. The scattering clause is guarded by those and by `f^in(0,0,0) = 0` -- the
coefficient reading of `thm:MV`'s own `int h_in = 0` (`MATH-MAIN-mean-zero`), which
`Limit/EpsilonLimit/GlobalDensityTail.lean` shows is not optional: without it the bundle field
`Limit.ScatteringData.rhoTail` is **false**. Neither is a binder of this theorem.

## Interval and regime

`t = 0` for the trace; every `t > 0` for the equation; every integer horizon for uniqueness;
every `t >= 0` for both the field and scattering displays.

## Downstream users

None yet; this is a headline.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The scattering constant is a function of the class residual's licence constant `M`, not of the
  source parameters alone: its Duhamel factor is `retainedEnvelopeConst` at the energy ceiling
  `max 0 M`. `M` is a repository licence, quantified after the datum, so this is weaker than
  `thm:MV`'s "depends only on the fixed parameters and on `f^0`" by exactly that one argument.
- The scattering profile `g_infinity` is bound inside the `eps_0` quantifier.
- The construction constants use higher equilibrium norms not yet controlled by the displayed
  source bounds (`MATH-R12-equilibrium-constant-uniformity`). Schwartz regularity supplies
  finiteness; a quantitative uniform bound is a separate obligation.
- The scattering clause's carrier is `Limit.GlobalEquationFamily.scatCoeff` at
  `publicTraceOrder d`, not the physical solution `H.globalClassicalSolution`; the two are
  connected by the coefficient-datum boundary this repository has carried since R1.

## R12 zero-smallness endpoint disclosure (2026-09-13)

The source-to-internal smallness conversion currently assumes a strictly positive budget eps0. The source norm itself may equal zero, so the zero-smallness endpoint is not covered; this inherited omission is tracked by MATH-R12-zero-smallness-source for Packet F.
