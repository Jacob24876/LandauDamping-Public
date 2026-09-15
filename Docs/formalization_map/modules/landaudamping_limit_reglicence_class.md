---
module_path: LandauDamping/Limit/RegLicence/Class.lean
import_path: LandauDamping.Limit.RegLicence.Class
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - regularized-solution
  - hypothesis-class
alignment:
  - label: eq:P15a-uniqueness-class
    declaration: RegClass
    source: p15a-cauchy-repair
    status: partial
    divergence: The Lean class replaces the source's abstract continuity/energy class by explicit Sobolev, Gevrey, integrability and finiteness fields, including the epsilon-uniform energy bound, primitive equilibrium-data finiteness, and integer-order bookkeeping required by the landed estimates; its non-horizon fields are stated on `Set.Ici 0` rather than on all of the time line.
---

# Regularized Cauchy class

## Main definitions

2026-09-07 trace correction: the numerical `henerTop` sum now stops at degree `d / 2 + 2`. This is a retained-energy subsum under public `m > d + 4`. Qualitative top-range finiteness is unchanged. Source implementation; Lean verification pending.
- `RegClass` — the analytic size, regularity, measurability and finiteness data for one regularized profile solution on a fixed horizon.

## Main theorems
- `RegClass.hint_zero_at` — every positive heat scale is integrable against a licensed zeroth-moment fibre, derived from `RegClass.hfinTop` and `RegClass.hmeasfib`.

## Mathematical role
Provides the equation-free single-solution hypothesis bundle consumed by regularized difference estimates.

## Downstream users
`RegDiffLicense`, the linear/remainder estimates, and regularized Cauchy stability.

## Compatibility notes
No field mentions an equation, right-hand side, `HasDerivAt`, or a derived nonlinear term. The two
components of `hfin` serve distinct consumers: intermediate-order commutator estimates and live
Gevrey-energy regularizer estimates. `hboundMid` and `hf0bound` restore the two numerical
intermediate-order size fields inherited from `UnregClass`; unlike mere finiteness, they control
respectively the epsilon-uniform commutator and equilibrium-gradient constants. The inherited
`hf0meas` and `hf0measFibre` fields provide the product and fibre measurability needed to derive the
`gradVCoeff` data bounds rather than storing a derived gradient hypothesis. The numerical
`hf0boundOne` companion records the inherited equilibrium size at the exact `q0+1` order consumed
by `sum_sobolevNormQ_gradVCoeff_le`; `hf0bound` alone does not supply that numerical descent. The
inherited `hWconj` and `hbconj` fields discharge the exact real-pairing cancellation through
`fieldCoeff_conj`. The separate `q0+1` field `hbound` remains the streaming estimate's input.

**Time range.** Every field that is not already restricted to the horizon `Set.Icc 0 T` is stated
on `Set.Ici (0 : ℝ)` — `hbconj`, `hvelTop`, `hareg`, `hS3`, `hS3mid`, `hL2`, `hL2Top`, `hfin`,
`hfinTop`, `hmeasfib`. This is a hypothesis weakening against the earlier all-real-time
convention, adopted after a census found no consumer anywhere in the tree that evaluates one of
these fields at a time that could be negative, and it matches the range on which the regularized
existence theory (and `RegProfileSolution.heqn` itself) supplies these data. See
`MATH-R8-epsilonlimitsetup-uniform-regclass`, correction (3′).

**The deleted `hint` field (2026-09-05).** `RegClass` used to carry a field asking for existence of
the regularizer's heat convolution `∫ θ_ε(η−ξ) · S.a t α k ξ dξ` at *every* multi-index `α`. It is
deleted, not narrowed, because it was **redundant**: `RegClass.hint_zero_at` above derives the
`α = 0` case from two other fields of the same structure (`hfinTop` and `hmeasfib`), and a census
of the whole tree found the field spent at `α = 0` and nowhere else — eight sites, in
`Limit/RegCauchy/Lin.lean` (5), `Rem.lean` (1) and `RemAssembly.lean` (2), every one of them
`C.hint t ht 0`, each now reading `C.hint_zero_at C.heps t ht`. Outside the Gevrey range
`|α| ≤ ⌊m⌋ + 1` the construction asserts nothing about `S.a t α`, so the all-`α` binder was the one
qualitative obstruction to inhabiting the class at the constructed witness. `hint_zero_at` moved
here from `Limit/RegCauchy/Rem.lean` because both of its inputs
(`Limit.mixedCoeffL2_of_gevrey_ne_top`, `FieldTrace.integrable_thetaepsHeat_mul_fiber`) are already
in scope in this module, and because the five `Lin.lean` consumers sit upstream of `Rem.lean`. The
same deletion was made in `Limit.RegClassResidual` and `Limit.RegClassQual`. No conclusion moved,
no `sorry`, no new axiom; it is a pure hypothesis weakening of every consumer.
See `MATH-P15D-regclass-globaldata`.

Two docstrings in `Limit/RegLicence/` — `QualFibre.lean`'s module header and general-index lemma,
and `Numerical.lean`'s two lists of the qualitative fields — still name `hint` as a live `RegClass`
obligation. They were out of scope for the packet that made the deletion (concurrent packets held
both files open) and are tracked as `HYG-P15D-hint-deletion-stale-prose`. Nothing in either file
fails to build; `Limit.integrable_thetaepsHeat_mul_moment_of_gevrey_fin` is still true and is now
simply unconsumed.

## Deferred tasks
None.
