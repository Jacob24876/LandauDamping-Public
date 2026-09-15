---
module_path: LandauDamping/Limit/EquilibriumBridge/SchwartzMoments.lean
import_path: LandauDamping.Limit.EquilibriumBridge.SchwartzMoments
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - schwartz
  - fourier-normalization
---

# The `(2pi)^{|alpha|}` reconciliation — the constructed family **is** cleanLD's velocity moment

## Main definitions

- `coordMonomial alpha` — `v |-> prod_j v_j^{alpha_j}`, cleanLD's `v^alpha`, complexified.
- `momentSchwartz alpha g` — `(-2 pi i)^{|alpha|} v^alpha g`, as a Schwartz map. The constant is
  carried inside so the induction never has to move a scalar through the Fourier integral.

## Main theorems

- `hasTemperateGrowth_coordMonomial` — each coordinate is a continuous linear functional, so the
  monomial has temperate growth and `SchwartzMap.smulLeftCLM` against it preserves the Schwartz
  space. This is what lets the induction run entirely inside `Schwartz`.
- `coordMonomial_update_succ` — raising one exponent multiplies the monomial by that coordinate.
  The matching degree bookkeeping is the landed `FieldTrace.sum_update_succ`, which the same
  `coordDerivE` fold induction already needed in
  `Base/FieldTrace/FiberSobolev/BracketWeight.lean`.
- `momentSchwartz_apply`, `momentSchwartz_zero` — the pointwise formula and the base case.
- `iteratedCoordDerivE_fourier` — **the multi-index Fourier differentiation identity for Schwartz
  data**, `d_eta^alpha (Fourier f0) = Fourier((-2 pi i v)^alpha f0)`. Induction on `|alpha|` from
  `SchwartzMap.lineDerivOp_fourier_eq` at `m = e_j`, with `<v, e_j> = v_j`
  (`EuclideanSpace.inner_single_right`) and the fold-form add-one lemma
  `FieldTrace.coordDerivE_iteratedCoordDerivE` (Clairaut).
- `analyticMomentFamilyOfSchwartz_eq_fourier_moment` — **the reconciliation**:
  `Limit.analyticMomentFamilyOfSchwartz f0 alpha 0 = (-2pi)^{|alpha|} Fourier(v^alpha f0)`. The
  `(-i)^{|alpha|}` of the naming convention and the `(-2 pi i)^{|alpha|}` of Mathlib's transform
  combine to a **real** constant, `((-i)(-2 pi i))^{|alpha|} = (-2pi)^{|alpha|}`.
- `norm_analyticMomentFamilyOfSchwartz` — the same in norms: each summand of
  `Limit.physicalMomentSum` is `(2pi)^{|alpha|}` times cleanLD's own.

## Mathematical role

`Limit.analyticMomentFamilyOfSchwartz` is defined on the Fourier side, because that spelling makes
`ass:P07-f0`'s naming equation pure calculus. This module identifies it with cleanLD's *physical*
moment, so that `Limit.physicalMomentSum` of the constructed family is cleanLD's displayed
`sum_{|alpha| <= M_0} ||e^{lam |grad_v|}(v^alpha f0)||_{L2}` up to the factor
`(2pi)^{|alpha|} <= (2pi)^{M_0}` — absorbed into `delta0`, whose dependency list already contains
`M_0`. Register entry `MATH-MAIN-equilibrium-public-bridge`'s trigger requires this "in the same
commit"; before this module it was only asserted in a docstring.

Note the direction: this is the **dual** of `FieldTrace.fourier_iteratedCoordDerivE`
(`Fourier(d^alpha g) = (prod (2 pi i xi_j)^{alpha_j}) Fourier g`), which differentiates *before*
the transform. Neither implies the other without an inversion step, so both are stated.

### One measured obstacle worth recording

The `R`-action on `C` that `SchwartzMap.smulLeftCLM` produces (through `NormedSpace R C` in the
Schwartz-space section) is only *default*-transparency equal to `Complex.instSMulRealComplex`, so
`rw` and `simp only` with `Complex.real_smul` report "no occurrence" on a goal that visibly
contains `r . z`. Two steps here therefore use `erw`, each with a comment; it is the same class of
instance mismatch that `Limit.norm_iteratedCoordDerivX_weight_mul_gauss_le` records for the
`NormedRing C` norm.

## Downstream users

None yet. This is the normalization audit of `Limit.equilibriumClass_of_schwartz`'s hypothesis
against `cleanLD.tex` `thm:MV`'s display, so its consumer is the fidelity record.

## Compatibility notes

No time variable, no `eps`, no radius, no smallness. Every dimension `d`, every multi-index, every
Schwartz `f0`. Global on `R^d`.

## Deferred tasks

- No `alignment:` rows: no labelled source statement is formalized here. The `thm:MV` row this
  module supports is on `landaudamping_limit_equilibriumbridge_schwartzdatum.md`, whose
  `divergence:` cites `analyticMomentFamilyOfSchwartz_eq_fourier_moment` for the `(2pi)` clause.
- **Four declarations here mention no Landau-damping object at all** and are pure Schwartz-space
  harmonic analysis: `coordMonomial`, `hasTemperateGrowth_coordMonomial`, `momentSchwartz` (with
  its `_apply`/`_zero`/`coordMonomial_update_succ`), and `iteratedCoordDerivE_fourier`. The last is
  the exact dual of the landed `FieldTrace.fourier_iteratedCoordDerivE`, so its home is beside that
  lemma or in `AnalysisBase`'s harmonic-analysis layer. Recorded on
  `PROM-R3-equilibrium-bridge-general` and kept in the paper layer for now, on the reason that
  entry gives.
