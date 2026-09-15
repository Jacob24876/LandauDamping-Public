---
module_path: LandauDamping/Limit/GlobalData/ConjSym.lean
import_path: LandauDamping.Limit.GlobalData.ConjSym
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p00
  - reg-profile
  - existence-theory
  - global-data
  - conjugate-symmetry
  - uniqueness
---

# `LandauDamping/Limit/GlobalData/ConjSym.lean`

## Main theorems

- `conjSymmetric_glue_of_horizonFamily` — the glued field of a Duhamel horizon family is conjugate-symmetric at every real time, given a conjugate-symmetric potential, equilibrium and datum.

## Mathematical role

`Limit.conjSymmetric_of_duhamel` (`Limit/Existence/Barrier/Main.lean`) propagates conjugate
symmetry from the datum to a Duhamel solution **on one two-sided window** `[-σ, σ]`: the reflected
field `𝒞w` solves the same Duhamel problem with the same datum — that is the equivariance of the
order-`0` vector field, `Limit.regProfileRhsZero_conjRefl` — and `Limit.duhamel_unique_long`
identifies the two. The unconditional existence chain does not produce one solution on one window:
it produces a *horizon family* `c : ℕ → ℝ → MixedCoeffField d d`, each member solving on its own
`[-n, n]`, and reads them off through `Limit.glue`.

This module is the one-line bridge between those two shapes. At a time `t` the glued field *is* the
member at the covering horizon (`Limit.glue_apply`, definitional), and `t` lies in that member's own
window (`Limit.abs_le_glueIndex`), so the window statement applies verbatim. The envelope constant
is a bare function `B : ℕ → ℝ` of the horizon — nothing here reads its shape, so the statement is
indifferent to the `Limit.barrierHi` grading its callers supply.

## Downstream users

`Limit.exists_regProfileSolution_globalData13_unconditional` and
`Limit.exists_regProfileSolution_globalData13_extraMoment` (`Limit/GlobalData/Solution.lean`,
`Limit/GlobalData/SolutionTop.lean`), each of which returns the resulting conjugate symmetry as its
twelfth clause. Through them:

- `Limit.exists_globalData_of_classes` and `Limit.global_bound_of_classes`, which **no longer carry
  the `hcconj` licence** of `DEC-P23-headline-licences`;
- `Limit.exists_epsilonLimitSetup_of_classes`, which now *hands* `Limit.RegClassResidual.hbconj` to
  its `hres` hypothesis rather than asking for it.

## Compatibility notes

### This is not a discharge of `MATH-P08-conjsym-open`

That register entry is about the *equivalence* "`f` real a.e. ⟺ `f̂` conjugate-symmetric", whose
backward direction needs a Mathlib conjugation law for `Lp.fourierTransform` that does not exist.
What is proved here is bare conjugate symmetry of **one constructed object**, by propagation from a
conjugate-symmetric datum through an ODE-uniqueness argument. No Fourier conjugation law is used
anywhere beneath it and none of its inputs mentions one. `MATH-P08-conjsym-open` stands unchanged;
this module is the cross-reference the entry's lead (correction (4′) of
`MATH-R8-epsilonlimitsetup-uniform-regclass`) asked someone to price first.

### Hypotheses

`MATH-P08-Wreal`'s conjugate symmetry of `Ŵ` binds here, as it does everywhere in the barrier
chain, together with conjugate symmetry of the equilibrium's order-`0` fibre and of the datum.
Those three are already hypotheses of the construction this module serves, so nothing new travels.

## Deferred tasks

None. `MATH-R8-epsilonlimitsetup-uniform-regclass` is narrowed by this module (its correction (4′)
no longer blocks), not closed.
