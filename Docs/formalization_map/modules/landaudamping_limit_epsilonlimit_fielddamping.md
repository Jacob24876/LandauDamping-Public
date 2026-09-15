---
module_path: LandauDamping/Limit/EpsilonLimit/FieldDamping.lean
import_path: LandauDamping.Limit.EpsilonLimit.FieldDamping
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - field
  - epsilon-limit
  - landau-damping
  - r10
  - lower-semicontinuity
---

# The `eps -> 0` passage for a weighted mode sum of the field coefficients

## Main theorems

- `EpsilonLimitSetup.tsum_weighted_limitFieldCoeff_le` — Fatou at an arbitrary modewise weight: a
  bound holding at every scale along an approach to `0` from the right, with ONE constant, holds
  for `EpsilonLimitSetup.limitFieldCoeff`.
- `EpsilonLimitSetup.gevreyFieldDamping_of_uniform` — the same at `cleanLD.tex`'s own Gevrey
  weight `e^{2 lam2 <k, tk>^s}`.
- `EpsilonLimitSetup.limitFieldCoeff_eq_bare_limitCoeffRep` — the limiting field coefficient is
  `bareFieldCoeff D.W (D.limitCoeffRep t) t k j`, the Fourier side of `Limit.physicalField`.
- `EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform` — the display restated at that name, i.e.
  at the electric field the everywhere Vlasov equation is written with.

## Mathematical role

`Limit.EpsilonLimitSetup.regFieldCoeff_tendsto` gives a **modewise** convergence
`fieldCoeff eps W ((S eps).a t 0) t k j -> D.limitFieldCoeff t k j`, and `cleanLD.tex`'s field
display is a bound on a sum over ALL nonzero modes. This module supplies the missing half: in
`ENNReal`, `tsum` is a supremum of finite partial sums (`ENNReal.tsum_eq_iSup_sum`), and a finite
sum of limits is the limit of the finite sums, so every partial sum of the limiting series is a
limit of partial sums of the regularized ones and inherits their bound.

Every step of that argument consumes the same bound `B` at every scale. A bound whose constant is
produced after `eps` is fixed gives `B eps`, the filter limit of the partial sums is then at best
`<= liminf B eps`, and nothing follows. That is exactly what
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` calls "quantifier order rather than
a missing convergence", and `Limit.ptwise_density_and_field_bound_uniform_of_classes` is the
statement that supplies the uniform `B`.

## Why the approach is an arbitrary `eps : iota -> R` and not `nhdsWithin`

The regularized bound is only ALMOST EVERYWHERE in `t` — the null set is `GlobalData13.hvolt`'s,
i.e. the Volterra identity's, not the estimate's — and that null set moves with the scale. Only
countably many null sets union to a null set, so the passage has to be taken along a SEQUENCE.
Stating the hypothesis along an arbitrary approach `eps : iota -> R` with
`Tendsto eps l (nhdsWithin 0 (Ioi 0))` covers both readings: `iota = R`, `l = nhdsWithin 0 (Ioi 0)`
and `eps = id` recovers the plain `forall^f eps` form, and `iota = N`, `l = atTop` is what
`Limit/EpsilonLimit/UniformField/Display.lean` actually uses.

The weight is not asked to be nonnegative: `ENNReal.ofReal` truncates, so a sign hypothesis would
only narrow the statement.

## Compatibility notes

The `bare` form matters for the record. `Limit.physicalField W b t x j` is
`sum_k bareFieldCoeff W b t k j * latticeChar k x`, so bounding
`bareFieldCoeff W (D.limitCoeffRep t) t k j` is bounding the Fourier coefficients of the field that
`Limit.thm_MV_public`'s everywhere Vlasov equation is literally written with — not a
comparably-named object. `EpsilonLimitSetup.limitFieldCoeff_eq_bare_limitCoeffRep` is
`limitFieldCoeff_eq_bare` composed with `limitCoeffRep_of_mem`.

## Downstream users

`Limit.exists_epsilonLimitSetup_fieldDamping_of_classes`
(`Limit/EpsilonLimit/UniformField/Display.lean`).

## Deferred tasks

None opened here. The ALMOST-EVERY-`t` reading is inherited from the regularized bound and is
recorded on `_formalization/deferrals.yaml#MATH-R6R7-ptwise-everywhere`.
