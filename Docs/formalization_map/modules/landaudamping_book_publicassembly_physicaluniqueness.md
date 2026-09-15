---
module_path: LandauDamping/Book/PublicAssembly/PhysicalUniqueness.lean
import_path: LandauDamping.Book.PublicAssembly.PhysicalUniqueness
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - public-assembly
alignment:
  - label: thm:MV
    declaration: exists_physicalVlasovSolution_unique
    status: partial
    divergence: >-
      The uniqueness conclusion is on the closed `[0, T]` for a competitor asserted on the strictly
      larger half-open `[0, T₁)` with `T < T₁` (arbitrary, quantified inside the existential
      together with `K` and `L`, which is a strengthening of the blueprint's binder shape), not on
      the competitor's own horizon: `hC1` stops
      short of `T₁` and nothing connects `F' T₁` to `F' t` for `t < T₁`
      (`MATH-R10-competitor-htime-endpoints`). The equilibrium enters as
      `Limit.velocityDilate g0` rather than `g0`, which is what makes the constructed solution's
      equilibrium summand literally `g0`. Two binders the source's sentence does not name are
      added — `hM0n : d + 3 ≤ M0`, so the equilibrium's analytic moment order reaches the
      uniqueness range `2·momentTraceOrder d`, and `hg0real`, the equilibrium's real-valuedness,
      which the source has by the type of a distribution function and the `ℂ`-valued Lean carrier
      does not.
      **GATE U1's strengthened `(k, ℓ)` admissibility is the largest count and applies directly to
      this clause**: the class is `Limit.physClassFloorK d = 5d+6`, `Limit.physClassFloorL d = 2d+4`
      against `cleanLD.tex`'s `k > d/2+1`, `ℓ > d/2` — at `d = 3`, `k ≥ 21`, `ℓ ≥ 10` against the
      source's `k ≥ 3`, `ℓ ≥ 2` — so the clause covers strictly fewer competitors than the source
      asserts. Forced by the internal order the landed coefficient uniqueness spends
      (`DEBT-R9-class-order-enlargement`); owned by `MATH-R10-physical-class-order`.
      **Item 19.31's two counts on `Limit.PhysicalCompetitor` are inherited**: `hreal`, and the
      `ContDiff ℝ K` conjunct of `Limit.MemPhysHkEll` that the source's `H^k_ℓ` does not ask for
      (GATE U4-a).
      The theorem calls `Limit.exists_publicVlasovSolution` and inherits **that** theorem's
      recorded counts — the narrowed exponent range `s ∈ (1/3,1)`, the strengthened moment order
      `m > d+4`, a single horizon `T` rather than "every `T > 0`", the carried hypothesis classes,
      and the coefficient-spelled initial datum — not `Limit.thm_MV_public`'s, which are a
      different and only partly overlapping list. It further inherits item 19.32's three recorded
      divergences and `MATH-P15a-uniqueness-assembly`'s open residuals.
      **The conclusion exposes a coefficient family `b` that the source's sentence does not name,
      and pinning it to `F` takes two conjuncts rather than one.** The reconstruction identity is
      the first; `∃ C lam sig, ∀ t ∈ Set.Icc 0 T, HasMixedGevreyDecay (b t) C lam sig` is the second.
      Two rounds of the R10 closing audit (2026-09-12) established that weaker second conjuncts do
      not suffice, each with a machine-checked, sorry-free counterexample. The reconstruction
      identity alone sees each lattice fibre `b t k` only up to equality almost everywhere in the
      velocity frequency, whereas `Limit.physicalField W (b t)` reads `b t` only through
      `Limit.bareTrace (b t) t k = b t k (t • latticeToEuclidean k)`, i.e. at the countably many
      and hence Lebesgue-null points `η = t·k`; an indicator supported there defeats it. Fibre
      continuity alone also fails, because `Limit.latticeProfile` is a `tsum` and falls back on the
      junk value `0` for a non-summable family — the constant family has continuous fibres,
      identically zero reconstruction, and `bareTrace` identically `1`. Carrying the whole decay
      predicate supplies the summable majorant and the fibre continuity together, which are the two
      inputs `Limit.continuous_latticeProfile_freq` actually consumes, and is exactly the law the
      `ε`-limit representative carries and that eliminating the setup `D` from the conclusion would
      otherwise lose. Its three constants are bound outside the time binder, discharged from the
      landed `Limit.EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon` whose triple is
      `t`-free; the conjunct strengthens the conclusion and asks nothing new of any hypothesis. Still unasserted, and inherited rather than introduced
      here, is that this field is `F`'s **own** `∇W ∗ (ρ_F − n₀)`, which needs
      `MATH-R8-velocity-integrability`; whether the pinning conjuncts determine `b` uniquely given
      `F` is a separate open question, plausibly ordinary Fourier uniqueness inside the decay class
      and not owned by that entry.
---

# Items 20.5 and 20.6 — textbook uniqueness, publicly stated

## Main theorems

- `exists_physicalVlasovSolution_unique` — **the packet's headline**: the constructed solution is
  the only classical solution of the literal Vlasov equation in the physical class `H^K_L` with
  the same initial datum, for an **arbitrary** competitor.

## Mathematical role

This is the public face of the physical uniqueness clause. The competitor is
`Limit.PhysicalCompetitor`, `cleanLD.tex`'s own bundle of classical-solution hypotheses —
periodicity, `C¹` on the half-open horizon, real-valuedness, `H^K_L` membership with a continuous
norm, a continuous density, conserved mass, and the pointwise equation at the density's own field.
Nothing about Fourier coefficients, Gevrey radii, smallness, or the `ε`-regularization appears in
it, and the `ε`-limit setup `D` is eliminated by the existential.

Two further checks that the coverage is genuine rather than nominal:

- **The bundle's `f0` parameter is a phantom.** `Limit.PhysicalCompetitor`'s eight fields —
  `hper`, `hC1`, `hreal`, `hclass`, `hcont`, `hrho`, `hmass`, `hpde` — mention `f0` nowhere, so
  `PhysicalCompetitor W T₁ K L n₀ g0 F'` is *independent of* `g0`. The clause therefore imposes no
  hidden equilibrium constraint on the competitor: `g0` fixes only the constructed solution's own
  equilibrium, exactly as `cleanLD.tex`'s classical-solution definition does (it does not mention
  `f⁰` either).
- **The competitor's total mass `n₀` is quantified inside the clause**, not fixed by the theorem,
  so a competitor with any conserved mass is covered.

## The zero-leak audit (item 20.6)

Run against the pretty printer's output, not the source text. Fifteen forbidden tokens were
grepped over the printed uniqueness conjunct on 2026-09-12 — re-run after the binder
strengthening, and again after the pinning repair — and **all fifteen are absent**:
`MixedCoeffField`, `CoeffIndex`, `coeffMeasure`, `EpsilonLimitSetup`,
`EpsilonLimitEquationSetup`, `UnregClass`, `UnregProfileSolution`, `HkmSolution`,
`limitCoeffRep`, `limitMomentRep`, `profileReconstruction`, `physicalField`, `coeff`, `Coeff`,
`LatticeVec`. The module docstring carries the printed conjunct verbatim.

`LatticeVec` is absent from the whole conclusion — counted on the printer's output, three
occurrences in the statement and zero after the conclusion's leading `∃ S,`. It survives only in
the types of the binders `W`, `hW`, `hWconj`, the source's own kernel hypothesis inherited from
`Limit.thm_MV_public`
(item 16's). The pinning half does name one coefficient-space class predicate on purpose —
`Limit.HasMixedGevreyDecay`, in the conjunct
`∃ C lam sig, ∀ t ∈ Set.Icc 0 T, HasMixedGevreyDecay (b t) C lam sig` — which the section below
explains and 20.6 exempts along with the rest of that half.

`profileReconstruction` appears in the pinning and initial-datum conjuncts, and `physicalField`
in the Vlasov conjunct. Those are the blueprint's own exemption — item 20.5 says the Vlasov clause
is copied verbatim including its `physicalField` spelling and is therefore not part of 20.6's
audit — and the datum-side leak is item 17's (`MATH-R10-datum-physical-bridge`).

**The exemption is load-bearing, not a loophole.** An earlier draft quantified the field as a bare
`Efield : ℝ → X d → Fin d → ℂ` occurring in no other conjunct. That was a real weakening: the
Vlasov clause then asserted only that `F` solves *some* linear transport equation with a
velocity-independent drift, and `W` vanished from the existence half of the conclusion entirely, so
the theorem demanded the self-consistent field of the *competitor* while asserting nothing about
the field of the *constructed solution*. The landed statement restores the content: a coefficient
family `b` is quantified instead, `F` is its reconstruction, and the Vlasov conjunct's field is
`Limit.physicalField W (b t)` — built from that same `b` and the source's own kernel.

## What ties the field to `F`, and what does not

The module docstring carries this in full; the short form, because it is easy to get wrong twice:

- The reconstruction conjunct sees `b t` only through an **integral in the velocity frequency**, so
  it constrains `b t` only up to almost-everywhere equality.
- `Limit.physicalField W (b t)` sees `b t` only at the **countably many points `t · k`**
  (`Limit.bareTrace (b t) t k = b t k (t • latticeToEuclidean k)`), a Lebesgue-null set at
  `1 ≤ d`.

So the reconstruction conjunct **alone does not determine the field** — adding an indicator
supported on `{t · k : k}` changes no reconstruction and changes every `bareTrace`.

**Fibre continuity alone does not fix it either.** `Limit.latticeProfile` is a `tsum` over the
infinite lattice, so it returns Mathlib's junk value `0` on any non-summable family. The constant
family `fun _ _ => (1 : ℂ)` has continuous fibres, but `‖fourierMode k z‖` is a nonzero constant
independent of `k` (`FieldTrace.norm_fourierMode`), so the series is not summable, its
`profileReconstruction` is identically `0` — indistinguishable from the zero family — while
`bareTrace (fun _ _ => 1) t k = 1 ≠ 0` by `rfl`. The reconstruction argument
`Limit.continuous_latticeProfile_freq` closes by `continuous_tsum` from **both** `fiber_cont` and
the summable Gevrey majorant; taking only `fiber_cont` drops the half that makes the series
converge.

That is why the statement carries the **whole** predicate,
`∃ C lam sig, ∀ t ∈ Set.Icc 0 T, HasMixedGevreyDecay (b t) C lam sig`, discharged from the landed
`Limit.EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon`. It supplies majorant and
continuity together and excludes both families above. The parent
`Limit.exists_publicVlasovSolution` never needed to say this because its `D` carries the law;
eliminating `D` is what loses it.

The three constants are bound **outside** the time binder, per `AGENTS.md`'s constants
uniform-by-type rule. That is not cosmetic and not free-by-luck: the `_horizon` lemma's triple
`(gevreySupConst d P 0 D.M, lam P D.T, P.s)` is `t`-free, whereas the per-time
`hasMixedGevreyDecay_limitCoeffRep` produces a pair that moves with `t`. The first landing of this
conjunct used the per-time lemma and therefore the forbidden `∀ t, ∃ C` shape; the R10 closing
audit caught it and the uniform form cost nothing. The bound variable is `sig`, not `s`, so the
printed statement cannot be misread as sharing the theorem's Gevrey exponent.

## Interval and regime

`t ∈ Set.Icc 0 T` with `0 ≤ T`, the competitor on `[0, T₁)` for an arbitrary `T₁ > T`; class
floors `Limit.physClassFloorK d ≤ K`, `Limit.physClassFloorL d ≤ L` at an arbitrary `K`, `L`;
`1 ≤ d`; the landed public parameter window plus `d + 3 ≤ M0`.  `K`, `L` and `T₁` are quantified
**inside** the existential, so this is one `F`, unique against every regularity level and every
horizon beyond `T`.

## Downstream users

The end of `_formalization/r10_physical_uniqueness.blueprint.md`.

## R12 independent endpoint

`Book/PublicAssembly/IndependentTheorem.lean` now proves the complete independent conclusion,
including membership in the chosen uniqueness class and uniqueness on every finite lifetime.
The older theorem on this page remains an honest uniqueness-only companion. Its historical
constructed-class obligation is closed by the new route, under the approved finite moment budget.

## Deferred tasks

- **`MATH-R10-coefficient-family-determination`, filed at this landing.** The theorem exhibits a
  *pair* `(F, b)` and pins `b` to `F` well enough that the Vlasov conjunct's field is the field of
  the Gevrey family it exhibits. It does **not** assert that `F` determines `b` *uniquely* — that
  two `Limit.HasMixedGevreyDecay` families with the same `Limit.profileReconstruction` are equal.
  That looks reachable as ordinary Fourier uniqueness inside the decay class, but it is not
  landed. It is a **different** residual from the entry below, and is not owned by it.
- **`MATH-R8-velocity-integrability`, inherited.** The theorem does not assert that
  `Limit.physicalField W (b t)` is `F`'s **own** field `∇W ∗ (ρ_F − n₀)`. That reading needs
  `∫F dv = physicalDensity`, whose velocity-integrability hypotheses are that entry;
  `Limit.EpsilonLimitEquationSetup.classicalSolution`'s own docstring records the same limitation
  in the same words. A reader who wants only the displayed PDE at the displayed field owes
  nothing.
- **`MATH-R10-competitor-class-nonvacuity`, restated here because its trigger fired at this
  landing.** The theorem says that every `Limit.PhysicalCompetitor` with this datum equals `F`.
  It does **not** say that `F` is itself a `Limit.PhysicalCompetitor` — nothing yet proves
  `PhysicalCompetitor W T₁ K L n₀ g0 D.classicalSolution`. This is not a soundness problem (the
  uniqueness clause is true as stated) but a vacuity exposure: the bundle is inhabited, though so
  far only by degenerate witnesses. Closing it means running item 19's analysis direction at the
  constructed solution — `hpde` at the physical field spelling, plus joint `C¹` of the
  reconstruction — which is its own packet, not an addition to this one.
- The initial-datum conjunct still spells the perturbation as
  `Limit.profileReconstruction (f_in 0)`; that is `MATH-R10-datum-physical-bridge`, item 17's.
- No `sorry`, no `admit`, no custom `axiom`.
