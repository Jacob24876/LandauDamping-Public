---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/CalCKernel.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.CalCKernel
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - commutator
  - gaussian
  - sobolev-gevrey-weight
---

# P08 Stage C -- the `d = 1` mode algebra of `C_0`, and the reflected kernel

`Witness/CommutatorProfile.lean` reduced `eq:P08-Cdef` at the witness to a five-term sum of real
frequency integrals of `calCIntegrand`. This module evaluates that sum **at `d = 1`, `l0 = 1`,
`sigma = 1`, `lam = 0`**, where the Sobolev-Gevrey weight is the *polynomial* `1 + k^2 + eta^2` and a
closed form exists.

## Main definitions

- `latConst` -- a constant frequency-lattice vector at `d = 1`; every mode this computation touches is one.
- `latticeOne` -- the witness field mode at `d = 1`.
- `gaussMode` -- the mode scalar `gamma_eps(k) = e^{-eps^2(1+|k|^2)}`.
- `gaussWidth` -- the Gaussian factor `e^{-(tau+eps^2) x^2}`.
- `witProfile1`, `witProfileOn1` -- the witness profile at `d = 1`, indexed by the integer mode.
- `calCRm` -- the reflected polynomial kernel of the mode sum.

## Main theorems

- `latConst_apply`, `latConst_inj`, `funext_one_iff`, `latConst_zero`, `latConst_sub` -- the mode bookkeeping.
- `latticeOne_eq`, `latticeOne_ne_zero` -- the field mode.
- `latticeNorm_latConst_sq`, `latticeToEuclidean_latConst_apply`, `norm_sq_euclidean_one`, `inner_latConst`, `shift_apply_zero` -- the `d = 1` geometry.
- `sobolevGevreyWeight_one_add_one`, `sobolevGevreyWeight_latConst` -- the weight is a polynomial at `sigma + 1 = 2`, `lam = 0`.
- `gaussMode_pos`, `gaussMode_zero`, `gaussMode_one`, `gaussMode_two`, `gaussMode_neg_one`, `gaussMode_neg_two` -- the three mode scalars.
- `gaussWidth_pos`, `gaussWidth_eq` -- the Gaussian factor.
- `mem_witS_latConst`, `witProfileOn_latConst`, `witProfileOn1_of_mem`, `witProfileOn1_of_notMem` -- the profile as a function of the integer mode.
- `sum_witS_latticeOne`, `sum_witT_latticeOne` -- the five-element profile mode set and the two-element field mode set.
- `calCIntegrand_latConst` -- one mode of the integrand, with the field sum expanded.
- `calCIntegrand_latticeOne` -- **the five-mode collapse**: one Gaussian times the kernel plus its reflection.

## Mathematical role

**Why the specialization is an evaluation and not a redesign.** `witnessMainData` constrains only
`0 < d`, `0 < tau` and `0 <= s < 2`; `eps`, `sigma`, `lam`, `t`, `m` and `l0` are free parameters of
the definition. So `d = 1`, `l0 = latticeOne`, `sigma = 1` and `lam = 0` all lie inside the datum's
own admissible range: nothing about the datum changes, `witness_nondegenerate` and
`witness_main_estimate` are untouched, and `t` stays **arbitrary**, of either sign and any size.
That last point is what keeps this build inside the session's standing ruling that nothing useful may
drop to the trivial time. Gate `C-1` of the blueprint, branch `C-1-A`.

**`lam = 0` is an evaluation, not a retreat.** At `lam = 0` the weight is `<k,eta>^{sigma+1}`, which
at `sigma = 1` is `1 + |k|^2 + ||eta||^2 >= 1` and is the identity nowhere off the origin. Two
register entries used to assert the opposite; both now carry the correction with the old text quoted
(`MATH-P08-gevrey-schwartz-multiplier`, `MATH-P08-decomp-nonvacuity`), as does
`Gevrey/Nonlinear/Witness.lean`.

**The mode bookkeeping, done once.** Every mode of `witS latticeOne` and every shifted mode `k - e`
is a constant function `Fin 1 -> Z`, so the whole computation is arithmetic in one integer.
`funext_one_iff` is what replaces `decide`: `decide` does not fire on equality of functions, which is
the blueprint's own recorded risk, and routing every disequality through the single coordinate makes
all ten of them `omega`/`decide` facts about integers. Two of the ten `(k, e)` branches die because
at `k = +-2` the shift leaves the mode set.

**Why `gaussWidth` is a named definition.** This is load-bearing rather than cosmetic and it is the
one thing that made the five-mode collapse tractable. `ring_nf` normalizes *inside* function
arguments, so with the Gaussians written out inline, `Real.exp (-(tau + eps^2) * (x - t)^2)` is
rewritten to a different-looking exponent on the two sides of the identity and `ring` can no longer
see the three Gaussians as atoms -- measured, as a `ring` failure on a goal that is true. With
`gaussWidth` opaque the collapse is a plain polynomial identity in eight atoms and closes with
`norm_num` followed by one `ring`. The blueprint budgeted item 27 as "the single largest `ring` in
the plan" and offered a five-way per-mode split as the fallback; the split was not needed.

**What the collapse says.** The second half of the kernel is the first *reflected*: the `k -> -k`,
`eta -> -eta` symmetry of the datum in computable form. It **doubles** the first half rather than
cancelling it, and that is the entire mechanism by which `C_0` is nonzero. Term by term no sign
argument exists -- the zero mode's integral is not sign-definite in `t` -- and the sign appears only
after this sum. That is the precise sense in which the obstruction priced on
`MATH-P08-witness-calC-nonzero` was measured on the wrong object.

## Downstream users

- `Witness/CalC.lean` -- integrates `calCIntegrand_latticeOne` against
  `AnalysisBase.HarmonicAnalysis.GaussMoments`' moments to get the closed form
  `2 int gaussWidth(x) gaussWidth(x-t) calCRm(x) = calCValue`, and from it
  `calC_witnessMainData_ne_zero`. `gaussMode_zero`/`_one`/`_two` and `gaussWidth_eq` are the bridges
  that module uses to reach the blueprint's `Real.exp` spelling of the three mode scalars.

## Compatibility notes

**`calCRm` has no `tau` argument**, although the blueprint's item 26 gives it one. `tau` is genuinely
absent from the polynomial: `a = tau + eps^2` enters only through the two Gaussian factors. The
argument is dropped rather than shadowed, so no `unusedVariables` warning is suppressed.

`calCRm` is written with `gaussMode eps 0`, `gaussMode eps 1`, `gaussMode eps 2` rather than the
blueprint's `Real.exp (-(eps^2))`, `Real.exp (-2 eps^2)`, `Real.exp (-5 eps^2)`. The two spellings
agree by `gaussMode_zero`, `gaussMode_one`, `gaussMode_two`, which are proved here; using the mode
scalar directly is what lets the collapse be a syntactic polynomial identity.

## Deferred tasks

- `d > 1`, `alpha != 0`, `lam > 0` and general `sigma` -- all four are clauses of
  `MATH-P08-calC-general-parameters`. The obstruction is different in each case and is recorded
  there; only `alpha != 0` at `t = 0` is cheap.
