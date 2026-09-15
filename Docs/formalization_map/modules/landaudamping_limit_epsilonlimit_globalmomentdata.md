---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalMomentData.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalMomentData
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: def:P15-Xscat
    declaration: GlobalEquationFamily.globalMomentNaming
    status: partial
    divergence: >-
      The retained identities hold on the budgeted two-index range bounded by `mrange` with
      `mrange + 1 + q` at most `floor m` and `d < 2q`, not on the source's full range
      `floor m`; the regularity clause is asserted at the zeroth index only and against the
      Sobolev-Gevrey weight rather than unweighted.
tags:
  - epsilon-limit
  - r10
  - global-horizon
  - moments
---

# `LandauDamping/Limit/EpsilonLimit/GlobalMomentData.lean`

## Main theorems

- `summable_latticeNorm_pow_mul_exp_neg_mul_latticeBracket_rpow` -- the lattice sum of a Gevrey factor against an arbitrary polynomial factor converges.
- `summable_norm_bareFieldCoeff_pow` -- the field coefficients are polynomially weighted summable at every order, from joint Gevrey decay and the kernel bound.
- `EpsilonLimitSetup.summable_norm_bareFieldCoeff_pow_limit` -- that bound at a fixed-horizon epsilon limit, unconditionally.
- `GlobalEquationFamily.globalMomentNaming` -- the two-index velocity-moment naming identity at the global family.
- `GlobalEquationFamily.globalMomentMeasurable`, `GlobalEquationFamily.globalMomentFinite` -- measurability and weighted-coefficient-square finiteness of every global retained moment.
- `GlobalEquationFamily.globalMomentGevrey` -- joint Gevrey decay of every global retained moment, at the horizon-uniform constant.
- `GlobalEquationFamily.globalMomentRegularity` -- the `S3` fibre bundle of the global zeroth fibre.
- `GlobalEquationFamily.globalFieldPolynomialSummable` -- polynomially weighted summability of the global field's Fourier coefficients at every order.

## Mathematical role

Every identity `Limit.ScatteringData` asks of a retained velocity moment is a fixed-horizon
theorem of `Limit.EpsilonLimitSetup.limitMomentRep`, and the global moment family is that
representative at the horizon `ceil t + 1`; since the representative does not depend on the
horizon, each identity transports by a rewrite.

The polynomial-weighted field summability is not transport: the landed epsilon-limit statement
is the order-`0` case, and the general one costs one new lattice summability lemma plus its
transport through `Limit.norm_bareFieldCoeff_le_of_gevrey`.

## Compatibility notes

The budgets are the fixed-horizon ones and are the disclosed narrowing of the source's scattering
norm: `mrange + 1 + q` at most `floor m` for naming, `mrange + 2 + q` at most `floor m` for
regularity, with `d < 2q`. `Limit.ScatteringData.hreg` asks the regularity clause unweighted, at
every multi-index and at order `floor m`; that shape is not available at the epsilon limit at any
budget, and truncating the field is `MATH-R10-scatteringdata-untruncated-fields`.

## Deferred tasks

`MATH-R10-scatteringdata-untruncated-fields` -- the four `ScatteringData` fields still asserted
at every multi-index, of which `hreg` is the one this module cannot meet as stated.
