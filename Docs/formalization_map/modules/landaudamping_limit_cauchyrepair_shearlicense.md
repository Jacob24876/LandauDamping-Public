---
module_path: LandauDamping/Limit/CauchyRepair/ShearLicense.lean
import_path: LandauDamping.Limit.CauchyRepair.ShearLicense
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - summability
  - uniqueness
  - shear
  - streaming
---

# `Limit.ShearSummable`, derived — the criteria the pair-level licences run on

## Main theorems

- `shearSummable_of_shift_bound` — **the criterion**: an `ℓ¹` field mass plus a bound on the shear target at the shifted arguments, uniform in the summation variable, gives `Limit.ShearSummable`.
- `shearSummable_of_sup` — the criterion at a uniform sup bound.
- `shearSummable_dtMul` — the top-order transport shear, from a uniform sup bound on the field it transports.
- `shearSummable_dtMoment` — the moment-bracket shear, from sup bounds on the two moments the bracket reads.
- `shearSummable_lowerMoment` — the lower-moment remainder shear.
- `summable_weightedShear_of_envBound` — `Limit.CancelLicense`'s `h1` slot, from a pointwise envelope at the split's own order.
- `summable_commShear_of_envBound` — `Limit.CancelLicense`'s `h2` slot, from the same envelope.
- `shearSummable_gradVCoeff_of_zeroMode` — the equilibrium shear, summable unconditionally from homogeneity alone.

## Mathematical role

`Limit.ShearSummable t E u` is what makes a shear product *equal to what it is written as*:
`Limit.shearDot` is a `tsum`, and a non-summable family sends it to Mathlib's junk value. Until now
the repository had exactly two producers of it, and both are degenerate —
`Limit.shearSummable_of_eq_zero` (the field vanishes identically) and `Limit.shearSummable_reg`
(the *regularized* field `Limit.fieldCoeff ε` has finite mode support, `Limit.regModes`). Neither
survives at `ε = 0`: `Limit.bareFieldCoeff` has full lattice support. That is the content of
`MATH-P18-shearsummable-reg`, and it is why every unregularized consumer carries the predicate as a
hypothesis.

This module supplies the missing non-degenerate criterion, and it is elementary once the right two
facts are put next to each other:

* **the field has finite `ℓ¹` mass on the lattice** — `Limit.bareField_modeSums`, already derivable
  from `Limit.UnregClass`'s size data; and
* **the shear target is bounded uniformly in the summation variable** — which is what the Sobolev
  sup trace gives (`Limit.sobolevWeight_mul_norm_moment_le_xlowNorm_of_le`), *and* what survives
  the shift, because the streaming symbol is `l`-independent after it
  (`Nonlinear.dtSymbol_shift`).

The criterion's bound is allowed to depend on `(k, η, j)` — it is a bound in `l` only — which is
what makes it usable for `Limit.dtMul` and `Limit.dtMoment`, whose streaming factor is a constant
in `l` after the shift but grows with the outer frequency.

**The equilibrium term needs nothing at all.** `Limit.gradVCoeff f0 α` carries a bare `η_j` factor
that the shift does *not* cancel, so the uniform-bound route does not apply to it. It does not have
to: the equilibrium is homogeneous in position (`UnregProfileSolution.hf0hom`), so
`f̂⁰_β(k − l, ·)` vanishes for every `l ≠ k` and the lattice sum has **one** term. No field data, no
size data, no horizon and no bound on `η` enters.

**Two of `Limit.CancelLicense`'s nine slots.** `h1` and `h2` are summability statements about the
weighted shear split, whose summands carry `⟨k−l, η−tl⟩^{q}` *inside*. What they need is therefore
not a bound on `g` but a bound on `⟨·⟩^{q}·g`, i.e. `Limit.EnvBound q S g` — which is exactly the
weighted form of the same sup trace. `h2`'s weight is the difference
`⟨k,η⟩^{q} − ⟨k−l, η−tl⟩^{q}`, whose first term is a constant of the lattice sum and whose second is
absorbed by the same envelope; no cancellation is used, and none is needed for summability.

## Interval and regime

Every time `t ∈ ℝ` — no sign condition and no horizon — every lattice mode, every velocity
frequency, every component. The bound `B` (resp. the envelope constant `S`) is bound outside every
quantifier over `k`, `η`, `j` and `l`; the `dtMul`/`dtMoment` forms produce their own
`(k, η, j)`-dependent majorant *inside* the summability argument only, where the summation variable
is `l` and the majorant is constant in it.

## Downstream users

`HkmClass/PairLicense.lean`, which instantiates all eight at a pair of `Limit.UnregClass` members
and assembles the ten `Limit.ShearSummable` fields of `Limit.UnregDiffLicense`.

## Deferred tasks

The seven remaining slots of `Limit.CancelLicense` — `hmeas`, `hint`, `habs`, `hIA`, `hIC`, `hSC`,
`hcommmeas` — are **not** here. They are measure-theoretic rather than summability-theoretic
(Bochner integrability of an `η`-integral and of a `tsum`, absolute summability over the orbit, and
product-measure measurability of `Limit.commCoeff`), and the register entry
`MATH-P15a-uniqueness-assembly` carries the measurement of what they would cost.
