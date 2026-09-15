---
module_path: LandauDamping/Limit/EpsilonLimit/ConjSym.lean
import_path: LandauDamping.Limit.EpsilonLimit.ConjSym
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - epsilon-limit
  - conjugate-symmetry
  - uniqueness
---

# Conjugate symmetry of the epsilon-limit zeroth-moment representative

## Main theorems

- `EpsilonLimitSetup.limitCoeffRep_conj` — the Hermitian symmetry `a(-k,-η) = conj (a(k,η))` transfers from the regularized zeroth moments to `EpsilonLimitSetup.limitCoeffRep`, at **every real** `t`.
- `EpsilonLimitSetup.limitCoeffRep_conjRefl` — the same fact packaged as a fixed point of `Limit.conjRefl`, which is the form the exact-cancellation callers and the realness criterion consume.

## Mathematical role

`eq:P15a-exact-cancel`'s cancellation mechanism (`Limit.bareFieldCoeff_conj`) consumes conjugate
symmetry of the field-generating coefficient as its hypothesis `hbconj`. At the regularized level
this is discharged from `RegClassUniq.hbconj`, itself `Limit.conjSymmetric_of_duhamel`; at the
epsilon limit no such fact existed, which is what register entry
`MATH-R8-reconstruction-real-valued` names as its blocker.

The proof is the standard limit transfer: conjugate symmetry is a closed pointwise condition,
`limitCoeffRep` is a pointwise limit of the regularized zeroth moments
(`regZeroMoment_tendsto_limitCoeffRep`) along `𝓝[>] 0`, and conjugation is continuous, so the two
limits agree by uniqueness of limits. Outside the horizon `[0,T]` the representative is totalized
by `0`, where the identity is trivial — which is why the conclusion is stated at every real `t`
rather than only on the horizon.

## Interval and regime

Every real `t`; every dimension `d`; every lattice mode `k` and velocity frequency `η`. The
hypothesis is read only at **positive** scales, the only range at which `EpsilonLimitSetup`
asserts anything about its members. No regularization parameter survives in the conclusion.

## The hypothesis is not a new licence

`hconj` is verbatim the fifth conjunct returned by `Limit.exists_epsilonLimitSetup_of_classes`,
read through that theorem's final conjunct `(Dset.S eps).a t alpha = (S eps).a t alpha`. It is
therefore available at every setup arising from the admissible classes, and carries no assumption
beyond `hf0conj`/`hinconj` on the datum, which that theorem already takes.

## Downstream users

None yet. The intended consumer is the exact-cancellation route at the epsilon limit, which is
blocked for an unrelated reason — see `MATH-R9-sobolev-trace-obstruction`.

## Deferred tasks

- `MATH-R8-reconstruction-real-valued` is **advanced, not closed**: the Hermitian symmetry this
  entry named as missing for `limitCoeffRep` is now landed, but the entry's trigger asks for
  `EpsilonLimitEquationSetup.classicalSolution` to be *proved real-valued*, which additionally
  needs the double Fourier inversion of a Hermitian-symmetric field to be real. That step is not
  attempted here.
- `MATH-R9-sobolev-trace-obstruction` records why the Stage 1 consumer of this lemma does not
  exist: the fixed-order Sobolev energy route is refuted at its trace step.
