---
module_path: LandauDamping/Book/PublicAssembly/Global.lean
import_path: LandauDamping.Book.PublicAssembly.Global
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_publicGlobalVlasovSolution
    status: partial
    divergence: >-
      One of the source theorem's four clauses is proved -- existence, comprising the initial
      datum and the classical-solution property, now of one solution on the whole forward
      half-line rather than on a single horizon -- while uniqueness, the Landau-damping field
      display and the scattering display are absent; the datum is a coefficient family rather
      than a physical perturbation; the Gevrey range is narrowed and the moment order
      strengthened to `m > d + 4`; and the analytic class residual is carried as an antecedent
      inside the existential, exactly as `Limit.exists_publicVlasovSolution` carries it.
tags:
  - public-assembly
  - r10
  - global-horizon
  - thm-mv
---

# `LandauDamping/Book/PublicAssembly/Global.lean`

## Main theorems

- `publicLDParameters_trace_le` -- the trace-order condition at the public parameters, from `m > d + 4`.
- `exists_publicGlobalVlasovSolution` -- the source theorem's existence clause (initial trace and everywhere Vlasov equation), of one solution on the forward half-line, at the landed headline's own hypotheses minus the horizon.

## Mathematical role

`Limit.exists_publicVlasovSolution` produces a classical solution on a **single** horizon `T`;
the source asks for one solution on the forward half-line whose restriction to every `[0,T)` is
classical. This module closes that gap: one coherent horizon family, one classical solution, the
initial trace at time zero, and the everywhere physical Vlasov equation at every positive time
with no horizon binder.

## Compatibility notes

This is **not** the R10 blueprint's item 16 `exists_publicGlobalVlasovScatteringSolution`, which
additionally conjoins the scattering display. That clause needs a `Limit.ScatteringData` at this
carrier, whose `duhamelIncrement` field is supplied by `Limit/RetainedIncrement/`, a subtree that
does not currently build. The field-damping display is likewise absent; it is available at the
sibling `Limit.exists_publicVlasovSolution_fieldDamping`, which after the 2026-09-10
discharges carries exactly one further licence, `Limit.InitialClass` at the datum.

**The hypothesis list does not grow.** Binder for binder this theorem asks exactly what
`Limit.exists_publicVlasovSolution` asks, except that `T` and `hT0` are gone -- there is no
horizon to fix. It reaches the analytic class on the *residual* route
(`Limit.exists_globalEquationFamily_of_residual`), where the class residual is an antecedent
inside the existential at the returned scale family, which is how the landed headline states it.

An earlier draft reached it through `Limit.exists_regClassFamily_uniform_of_classes`, which buys
an epsilon-uniform constant and pays for it with `Limit.InitialClass` at the datum. That
constructor remains as `Limit.exists_globalEquationFamily_of_classes` for consumers that need the
uniform constant; it is the wrong one for a headline, because `InitialClass` is a genuine extra
restriction on the datum (three of its five fields are not implied by `MomentData`/`GevData`).

## Deferred tasks

`MATH-R10-comparator-carrier-gap` (the scattering clause), `MATH-R10-single-horizon` (closed for
these clauses by this module, open for `Limit.thm_MV_public` itself),
`MATH-R10-fielddamping-eps1-nonvacuity` (positivity of the window).

## R11 note (2026-09-11)

`Limit.exists_publicGlobalVlasovSolution` is retained as the leaner existence-only statement;
`Limit.thm_MV_public_global` (`Book/PublicAssembly/GlobalFourClause.lean`) has the same binder
list and the same single antecedent and asserts **all four** clauses of `thm:MV`, including the
two this page records as absent. The field clause became available because the datum class is now
a theorem (R11 Part A) and the returned family's Gevrey window is exported; the scattering clause
because `Limit.ScatteringData` is now inhabited at this carrier
(`Limit.GlobalEquationFamily.globalScatteringData`).
