---
module_path: LandauDamping/Physical/CompetitorConj.lean
import_path: LandauDamping.Physical.CompetitorConj
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - velocity-moments
---

# The competitor's coefficient field is Hermitian — `hbconj`

## Main theorems

- `velocityAnalysis_conj` — the velocity analysis map at a negated frequency is the conjugate of
  the map of the conjugate profile. Unconditional.
- `boxCoeff_conj` — the same in the position variable; the normalizing constant is real, so it
  survives the conjugation unchanged.
- `physCoeff_conj_of_real` — the analysis map of a real profile is Hermitian.
- `PhysicalCompetitor.physCompetitorFamily_conj` — **the item** (blueprint 19.18, the `hbconj`
  field of `Limit.UnregClassOn`).

## Mathematical role

`Limit.UnregClassOn.hbconj` asks that the zeroth coefficient satisfy `a(t, −k, −η) = conj a(t, k,
η)`, which is the Fourier-side form of "the distribution function is real". This is the one place
the competitor's `hreal` field is spent.

It is only bookkeeping: both characters of the analysis map are conjugated by negating their
frequency, so conjugating the iterated integral and pulling the conjugation through
(`MeasureTheory.integral_conj`, twice) turns the coefficient at `(k, η)` into the coefficient at
`(−k, −η)` of the conjugated profile. If the profile is real, that is the profile itself. No
integrability hypothesis is needed: at a non-integrable integrand both Bochner integrals are the
junk value, whose conjugate is the junk value.

## Faithfulness

**weaker on two counts, both about reality.**

- the competitor is additionally assumed real-valued — `Limit.PhysicalCompetitor.hreal`, a field
  of the bundle;
- **the equilibrium is additionally assumed real-valued** — `hf0real`, a hypothesis of the
  theorem itself and not a field of any bundle. Blueprint item 19.18 does not list it; it is
  needed because `Limit.physProfile` subtracts the equilibrium pointwise, so a complex
  equilibrium would spoil the reality of the profile even at a real competitor. It is free at
  every intended call site and is the same pin as `hf0conj` in the coefficient layer.

`cleanLD.tex`'s `f` is a distribution function and is real by definition; the Lean carrier is
complex-valued and does not encode it. Same class of pin as `hf0conj`/`hinconj`
(`MATH-P08-Wreal`); the constructed solution's own reality is separately open
(`MATH-R8-reconstruction-real-valued`).

## Interval and regime

Every `d`, `K`, `L`, `T`, time, lattice mode and velocity frequency; no class membership and no
integrability. No smallness, no Gevrey, no epsilon.

## Downstream users

Blueprint item 19.32 (the `hbconj` field of `Limit.UnregClassOn`).

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
