---
module_path: LandauDamping/Book/PublicAssembly/GlobalEquilibrium.lean
import_path: LandauDamping.Book.PublicAssembly.GlobalEquilibrium
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_publicGlobalVlasovSolution_physicalEquilibrium
    status: partial
    divergence: >-
      Inherits every recorded divergence of `Limit.exists_publicGlobalVlasovSolution` verbatim and
      adds none -- one of the source theorem's four clauses is proved (existence, comprising the
      initial datum and the classical-solution property, of one solution on the forward
      half-line), while uniqueness, the Landau-damping field display and the scattering display
      are absent; the perturbation datum is still a coefficient family rather than a physical
      one; the Gevrey range is narrowed and the moment order strengthened to `m > d + 4`; and the
      analytic class residual is carried as an antecedent inside the existential. What is
      **removed** relative to the statement it restates is the equilibrium summand's own
      divergence: the initial-trace clause now carries the source's literal `f^0(v)` rather than
      the dilated proxy `velocitySynthesis (Fourier f^0)` recorded by
      `MATH-R10-competitor-coefficient-convention`.
tags:
  - public-assembly
  - r10
  - global-horizon
  - thm-mv
  - equilibrium
  - fourier-normalization
---

# `LandauDamping/Book/PublicAssembly/GlobalEquilibrium.lean`

## Main theorems

- `exists_publicGlobalVlasovSolution_physicalEquilibrium` -- the source theorem's existence clause (initial trace and everywhere Vlasov equation) of one solution on the forward half-line, identical to `Limit.exists_publicGlobalVlasovSolution` in every binder and hypothesis but with the **literal** `f0 v` in the initial-trace clause in place of the coefficient-spelled `profileReconstruction (analyticMomentFamilyOfSchwartz f0 0) 0 v`.

## Mathematical role

The landed public global theorem leaves its initial-trace clause coefficient-spelled, with the
equilibrium summand unreduced. The register entry
`MATH-R10-competitor-coefficient-convention` records why: that summand is
`velocitySynthesis (Fourier f0)`, which is the dilated proxy `(2pi)^{-d} f0(./(2pi))` and not
`f0`, so no reduction to `f0 v` was available and the reading `F(0) = f0 + h_in` was prose only.

`Limit.velocityDilate` (`Physical/EquilibriumDilation.lean`) removes the obstruction. It is a
dilation of the Schwartz argument, **onto** the Schwartz space -- `Limit.velocityDilate_surjective`,
proved from the explicit reciprocal dilation `Limit.velocityDilateInv` rather than asserted -- so
reading the landed theorem at `velocityDilate f0` quantifies over exactly the same equilibria and
is a restatement rather than a restriction; and it is normalized so that
`Limit.equilibriumSummand_velocityDilate` collapses the equilibrium summand to `f0 v` on the nose.
The proof here is that theorem plus one rewrite.

By `Limit.schwartzProfile_velocityDilate` the hypotheses `hfinL2` and `hmom`, read at the dilate,
are `cleanLD.tex`'s own weighted `L^2` conditions on `f0` in the source's `2pi`-free velocity
convention.

## Non-vacuity

Inherited, and not weakened by the restatement. `Limit/EquilibriumBridge/GaussianSchwartz.lean`
exhibits a Schwartz `g` satisfying the equilibrium hypotheses; by `Limit.velocityDilate_surjective`
that `g` is `velocityDilate (velocityDilateInv g)`, so the hypotheses here are satisfied at
`f0 := velocityDilateInv g` and the statement is not vacuous.

## Compatibility notes

This is a **restatement**, not a new theorem, and it is purely additive:
`Limit.exists_publicGlobalVlasovSolution` is unchanged and still carries the coefficient-spelled
clause. The same one-line rewrite applies verbatim to the other four public carriers of the
initial-trace clause (`PublicAssembly.lean`, `PublicAssembly/Existence.lean`,
`PublicAssembly/FieldDamping.lean`, `PublicAssembly/GlobalFourClause.lean`); only the global one is
done here.

## Deferred tasks

The datum-side counterpart is untouched: `f_in` is still abstract coefficient data, and turning its
summand into a physical `h_in(x,v)` is `MATH-R10-datum-physical-bridge`, open.

The uniqueness clause's competitor side is **no longer** pending: `Physical/CompetitorEquilibrium.lean`
(2026-09-11) closes it, without editing `Limit.PhysicalCompetitor` at all --
`Limit.physCompetitorFamily_schwartz` identifies the competitor's own family of the literal `f0`
with `Limit.analyticMomentFamilyOfSchwartz (velocityDilate f0)` on the nose, and
`Limit.physProfile_eq_sub_equilibriumSummand` is the physical-space form of the same statement.
That commit closed `MATH-R10-competitor-coefficient-convention`.

What remains is **propagation, not decision**: four of the five public carriers
(`Limit.thm_MV_public`, `Limit.exists_publicVlasovSolution`,
`Limit.exists_publicVlasovSolution_fieldDamping`, `Limit.thm_MV_public_global`) still spell their
initial-trace equilibrium as a coefficient reconstruction, and this module is the template for
restating them. `MATH-R10-public-clause-literal-equilibrium-propagation`, open.

## Interval and regime

`t = 0` for the trace, `t > 0` for the equation, every `x` in the cover and every velocity --
`Limit.exists_publicGlobalVlasovSolution`'s own regime, unchanged.

## Faithfulness

`partial`, inheriting the restated theorem's divergences verbatim and adding none; strictly more
faithful to the source's display in the one respect recorded on the `alignment:` row.
