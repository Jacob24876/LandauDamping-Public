---
module_path: LandauDamping/Physical/Competitor.lean
import_path: LandauDamping.Physical.Competitor
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: PhysicalCompetitor
    status: partial
    divergence: the bundle adds `hreal` (the competitor is assumed real valued, which the `ℂ`-valued Lean carrier does not encode, as for `MATH-P08-Wreal`), and its class field inherits the continuous-derivative conjunct of `Limit.MemPhysHkEll`, where `cleanLD.tex`'s `H^k_ell` asks only for weak derivatives; the admissibility of `K`, `L` is not a field but a theorem-level hypothesis asserted at the strengthened floors of `MATH-R10-physical-class-order`.
tags:
  - hypothesis-class
  - uniqueness
  - physical-side
  - public-api
  - vlasov
---

# The physical competitor: `cleanLD.tex`'s classical solution, transcribed

## Main definitions

- `PhysicalCompetitor` — the hypothesis bundle: `cleanLD.tex:85-103`'s classical-solution
  definition together with `thm:MV`'s uniqueness-class condition, at a horizon `T`, orders `K, L`,
  total mass `n0` and Schwartz equilibrium `f0`. Eight fields: `hper`, `hC1`, `hreal`, `hclass`,
  `hcont`, `hrho`, `hmass`, `hpde`.

## Main theorems

- `PhysicalCompetitor.memPhysHkEll_sub` — the perturbation `F(t) − f⁰` lies in the same class as
  `F(t)`. This is what lets `hclass` be stated the source's way, on `f(t)`, while every analysis
  layer works with the perturbation.
- `PhysicalCompetitor.periodic_sub` — the perturbation is `2π`-periodic in position, `f⁰` being
  independent of `x`.

## Mathematical role

This is item 19.31 of `_formalization/r10_physical_uniqueness.blueprint.md` and **the only place
the public uniqueness clause's binders are named.** Everything the clause quantifies over is a
field here, so the vocabulary audit of the public statement reduces to reading this structure.

**Zero coefficient-space vocabulary.** No field mentions `MixedCoeffField`, `CoeffIndex`,
`coeffMeasure`, `EpsilonLimitSetup`, `EpsilonLimitEquationSetup`, `UnregClass`,
`UnregProfileSolution`, `HkmSolution`, `limitCoeffRep`, `profileReconstruction`, or any
`coeff`-named lemma. **After GATE U2-c there is no `gradW` parameter at all.** `W` occurs inside
`hpde`, through `Limit.physFieldOfDensity W ρ x j` — the lattice synthesis of `−i k_j Ŵ(k)·ρ̂(k)`,
where `ρ̂` is a box integral of the competitor's own physical density. `LatticeVec` therefore
appears exactly where Fourier series are the only well-defined realization of the source's field,
and nowhere else; that is not the leak GATE U2 forbids, which is Lean-only internal bookkeeping
with no counterpart in the source.

**Where each sentence of the source lands.** `hC1` is `f ∈ C¹_{t,x,v}([0,T) × 𝕋^d × ℝ^d)` with
`𝕋^d` realized as the `2π`-periodic lift (`hper`); `hmass` is "`n₀ := ∫∫ f` is constant in time",
named; `hrho` is `ρ ∈ C_{t,x}`; `hpde` is the Vlasov equation everywhere on `(0,T) × 𝕋^d × ℝ^d`
with `E_f = ∇W ∗ (ρ − n₀)` spelled through `Limit.physFieldOfDensity` under GATE U2-c (the
synthesis from the density's own mass-one coefficients, whose fidelity anchor is
`Limit.torusConv_gradW_eq_physFieldOfDensity`); `hclass` and `hcont`
are the uniqueness sentence's "`∑_{|α| ≤ ℓ}‖v^α f(t)‖_{H^k}` finite and continuous in `t`".

**Why `hpde` is written through a witness.** The equation is stated as `∃ Lf, HasFDerivAt … Lf …
∧ (a linear relation among three evaluations of `Lf`)` rather than through `fderiv`. That is not a
weakening: `HasFDerivAt … Lf (t,x,v)` *is* the source's `C¹` differentiability at the point, and
the witness form means no differentiability side condition has to be discharged before the
equation can be stated. The three directional evaluations `Lf (1, v, 0)` and `Lf (0, 0, e_j)`
pick out `∂_t f + v·∇_x f` and `∂_{v_j} f` exactly.

## Interval and regime

`t ∈ Set.Icc 0 T` for the class and the mass, `t ∈ Set.Ico 0 T` for the `C¹` regularity,
`t ∈ Set.Ioo 0 T` for the equation — the source's `[t₁,t₂)` / `(t₁,t₂)` split at `t₁ = 0`,
`t₂ = T`. Every `x` in the cover `X d` and every `v ∈ ℝ^d`; every `d`, `K`, `L` (no admissibility
floor is imposed here — the floors are theorem-level, so that GATE U1-c's strengthening stays
visible as one printed inequality per index).

## Downstream users

The class-membership and equation layers of
`_formalization/r10_physical_uniqueness.blueprint.md` (items 19.24-19.30 and 19.32), and through
them the public uniqueness clause of item 20.5.

## Compatibility notes

- `hclass` is on `F t`, not on the perturbation. `Limit.memPhysHkEll_sub_schwartz_iff`
  (`LandauDamping/Physical/EquilibriumClass.lean`) is what makes the two equivalent, and
  `PhysicalCompetitor.memPhysHkEll_sub` is the projection the analysis layers call. Without that
  bridge the public hypothesis would have had to be written on `F t − f⁰`, which is *not* the
  source's condition and would have been a further unrecorded divergence.
- The periodicity notion is the repo's standing `PeriodicBox.PeriodicX2pi`; blueprint item 19.1's
  proposed `Periodic2Pi'` was not declared (amendment A3).
- There is no `gradW` parameter (GATE U2-c). `hpde`'s field summand is
  `Limit.physFieldOfDensity W ρ x j`, whose bridge to the repository's coefficient-space field
  (`Limit.physFieldOfDensity_eq_physicalField`) is unconditional. The real-space
  `Limit.torusConv_gradW_eq_physicalField` remains landed in `LandauDamping/Physical/Field.lean`
  but is off the public path, because it needs `Continuous gradW`, which `cleanLD.tex`'s kernel
  hypothesis does not supply for `d ≥ 2`.

## R12 construction update

The constructed-solution membership obligation is closed in the independent public route:
`SourcePhysicalCompetitorAssembly.isPhysicalCompetitor_sourcePhysicalSolution` supplies the
full class, and `Book/PublicAssembly/IndependentTheorem.lean` proves the public conclusion
with both membership and uniqueness. The approved budget is L+floor(d/2)+2 at most m at most M0.
`MATH-R10-competitor-class-nonvacuity` is closed. Earlier descriptions below concern the older
uniqueness-only companion rather than the new independent theorem.

## Deferred tasks

- `MATH-R10-competitor-coefficient-convention` — **CLOSED** (2026-09-11). Identifying the
  competitor's coefficient family with `Limit.physMomentCoeff` verbatim is false by a sign
  `(-1)^{|α|}` and by a `2π` dilation of the velocity frequency. Both are resolved and **this
  bundle needed no edit**: the sign is absorbed competitor-side into
  `Limit.physCompetitorFamily`, and the dilation into the equilibrium binder, where
  `Limit.physCompetitorFamily_schwartz` proves the competitor's family of the **literal** `f⁰` *is*
  `Limit.analyticMomentFamilyOfSchwartz (velocityDilate f⁰)` with no residual constant, and
  `Limit.velocityDilate_surjective` makes that a relabelling rather than a narrowing. See
  `Physical/CompetitorEquilibrium.lean`.
- `MATH-R10-competitor-field-mode-normalization` — **CLOSED** (2026-09-11). The `ν_d` in `hpde`'s
  field leg is placed: `Limit.physFieldOfDensity` synthesizes the **mass-one** coefficient
  `Limit.massOneCoeff`, which is what a synthesis against the unnormalized character reads off, and
  `Limit.physFieldOfDensity_competitor` (`Physical/CompetitorField.lean`) is the resulting
  identification of this bundle's own field with `Limit.physicalField` at the competitor's family.
  **No field of this structure changed**; `hpde` reads verbatim as before.
- `MATH-R10-competitor-class-nonvacuity` — **nothing shows the *constructed* solution is a
  `PhysicalCompetitor`.** `thm:MV` says two things about `F`: that it is a classical solution, and
  that it is the unique one in the class. The public uniqueness clause will quantify over arbitrary
  competitors; the existence clause is spelled in coefficient terms. So after item 20.5 the theorem
  asserts "every competitor with this datum equals `F`" without asserting "`F` is a competitor".
  Not a soundness problem — the clause is true as stated — but a vacuity exposure: the bundle is
  inhabited only trivially so far (`F = 0`), and a witness without a nondegeneracy conclusion
  closes nothing.
- `MATH-R8-reconstruction-real-valued` — `hreal` is an added hypothesis because the Lean carrier is
  `ℂ`-valued. It is discharged for the *competitor* by assumption; the **constructed** solution's
  own reality is the open entry.
- `MATH-R10-physical-class-order` — the orders `K`, `L` at which the clause is admissible are the
  strengthened floors, not `cleanLD.tex`'s displayed `k > d/2+1`, `ℓ > d/2`. Recorded on the
  `alignment:` row above.
- `HYG-R10-physical-consolidation` — the `Physical/` layer's four known duplications and its one
  oversized file, all mechanical.
