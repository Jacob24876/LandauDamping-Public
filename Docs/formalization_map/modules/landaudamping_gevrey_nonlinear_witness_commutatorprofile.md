---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/CommutatorProfile.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.CommutatorProfile
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Cdef
    declaration: calC_witness_eq_sum_integral
    status: partial
    divergence: >-
      The source's `C_alpha := <B w_alpha, [B,L] w_alpha>` is evaluated here **at the exhibited
      datum `witnessMainData` and at the velocity multi-index `alpha = 0` only**, and the result is
      an identity for `(2 pi)^d` times the pairing rather than for the pairing itself -- the
      normalization sits on the left, where `plancherel_inner_sourceNormalized` puts it. Every other
      parameter is free (`0 < d`, `tau > 0`, `0 <= s < 2`, and `eps`, `sigma`, `lam`, `t`, `m`, `l0`
      arbitrary). The restriction to `alpha = 0` is what makes the profile a scalar multiple of a
      single even Gaussian, hence the integrand real; at `alpha != 0` a Hermite polynomial appears
      and the identity has to be restated. Recorded as `MATH-P08-calC-general-parameters`.
tags:
  - landau-damping
  - nonvacuity
  - commutator
  - gaussian
  - sobolev-gevrey-weight
  - parity
---

# P08 Stage C -- the witness commutator profile at `alpha = 0`, and `C_0 = 0` at `t = 0`

`Witness/Pairing.lean` turned `calC` at packet arguments into a finite sum of frequency integrals.
This module computes the three profiles that sum names, **at the velocity multi-index `alpha = 0`**,
and reads off the first thing the project can say about the *size* of `C_0`.

## Main definitions

- `witProfile` -- the witness profile at `alpha = 0`: `exp(-eps^2 (1+|k|^2)) exp(-(tau+eps^2) |eta|^2)`.
- `witProfileOn` -- the same, extended by `0` off the mode set `witS l0`.
- `calCIntegrand` -- `conj(A_k) Delta_k` of `eq:P08-Cdef` at `alpha = 0`, as a **real** function.

## Main theorems

- `witProfile_pos`, `witProfile_neg_eta`, `witProfileOn_neg_eta` -- positivity, and evenness in the frequency.
- `toSchwartz_witWw_zero`, `toSchwartz_witWw_zero_of_notMem`, `toSchwartz_witWw_zero_eq` -- `w_0`'s coefficient, on the mode set, off it, and unconditionally.
- `toSchwartz_witBW_zero` -- `B w_0` at every mode: the weight times the profile.
- `toSchwartz_witBLw_zero`, `toSchwartz_witLBW_zero` -- the two halves of the commutator at every mode.
- `witBW_S` -- `B w_gamma`'s mode set is `witS l0`.
- `calCIntegrand_eq` -- the complex integrand of `Witness/Pairing.lean` is the coercion of the real one.
- `calC_witness_eq_sum_integral` -- `eq:P08-Cdef` at the datum: a five-term sum of real frequency integrals.
- `mixedBracket_neg_eta`, `sobolevGevreyWeight_neg_eta` -- evenness in the frequency alone.
- `calCIntegrand_neg_of_t_eq_zero` -- at `t = 0` the integrand is odd.
- `calC_witness_eq_zero_of_t_eq_zero` -- `C_0 = 0` at `t = 0`, at every `d` and every other parameter.

## Mathematical role

**Why `alpha = 0`.** At `alpha = 0` the velocity monomial is absent
(`GaussProfile.monomialMul_zero`), so `w_0 = S_eps f_eps(t)` has the shape
`psi_k(eta) = exp(-eps^2 (1+|k|^2)) exp(-(tau+eps^2)|eta|^2)` on `witS l0` and `0` off it: **the
mode dependence is a positive scalar and nothing else**, and the frequency dependence is a single
real, positive, even Gaussian. Every quantity in the module is therefore real, which is why
`calCIntegrand` is a real-valued `def` and `calCIntegrand_eq` is the statement that the complex
integrand is its coercion.

This is also the measured refutation of the ground on which `MATH-P08-witness-calC-nonzero` was
priced. That entry recorded "the integrand is complex, and choosing the datum so the phase is
constant leaves a real integrand that is odd". At `alpha = 0` the integrand is real with **no**
phase choice at all -- and the oddness is a fact about `t = 0`, not about the datum.

**The general-mode forms of two landed lemmas.** `toSchwartz_witBLw` and `toSchwartz_witLBW`
(`Witness/Nondegeneracy.lean`) compute the two halves of the commutator **at the single mode
`2 l0`**, where the `e = -l0` summand of the transport is annihilated because `3 l0` is outside
`witS l0`. `toSchwartz_witBLw_zero` and `toSchwartz_witLBW_zero` are the same computation with that
isolation hypothesis **dropped**: both summands of `witT l0` survive, which is what a sum over all
five modes of `witS l0` needs. The two descent scalars still cancel by
`descendScalarC_mul_upliftScalarC`, exactly as in the landed pair.

**The `t = 0` theorem, and what it is not.** `calC_witness_eq_zero_of_t_eq_zero` proves `C_0 = 0` at
`t = 0`, at **every** `d` and every `eps, sigma, lam, s, tau > 0, l0`. The mechanism is parity: at
`t = 0` every frequency shift vanishes, the weight and the profile are even in `eta`
(`sobolevGevreyWeight_neg_eta`, `witProfileOn_neg_eta`), and the field pairing `<e, eta>` is odd, so
each of the five mode integrands is odd and each integral vanishes by
`MeasureTheory.integral_neg_eq_self`. That instance -- `Measure.IsNegInvariant volume` on
`EuclideanSpace R (Fin d)` -- resolves by `infer_instance` and needed no fallback; the blueprint had
flagged it as unconfirmed.

**This is not progress on `MATH-P08-t0`, and the distinction is the point.**
`prop:P08-t0-failure` needs `|C_0|` to be **large** at `t = 0`; this theorem says `C_0` is exactly
**zero** there, so `witnessMainData` is provably *not* a witness for that proposition. The paper's
own `t = 0` counterexample uses a datum concentrated at one large frequency `eta_* = R e_1`,
deliberately **not** even in `eta` -- which is precisely the hypothesis this datum fails. What the
theorem does settle is the *shape* of any true statement about `C_0 != 0`: it must carry `t != 0`.
It therefore shows `MATH-P08-witness-calC-nonzero` **as stated**, with no restriction on `t`, was
**false** for this datum rather than merely unproved.

## Downstream users

- `Witness/CalCKernel.lean` -- `calCIntegrand` and `sum_witS_latticeOne` are what the `d = 1` mode
  collapse is computed from.
- `Witness/CalC.lean` -- `calC_witness_eq_sum_integral` is the starting point of the closed form, and
  `calCIntegrand_eq` is what `integrable_calCIntegrand` reads the real integrand's integrability off.
  `calC_witness_eq_zero_of_t_eq_zero` is what makes the deliverable's `t != 0` hypothesis
  **necessary** rather than cautious.

## Compatibility notes

`calC_witness_eq_sum_integral` and `calC_witness_eq_zero_of_t_eq_zero` are stated through the
`letI D : MainData ... := witnessMainData ...` binder of `Witness.lean`, so their proofs open with
`change` onto the packet spelling `(witBW ...).elt (half_pos htau)`; the two are definitionally
equal (structure projection), but `rw` cannot see through the projection and `change` can.

The module sits **downstream of `Gevrey/Nonlinear/Witness.lean`**, not among its imports, because it
consumes `witnessMainData`. It is wired into the tree from `Gevrey/Nonlinear.lean`.

## Deferred tasks

- `calC != 0` at general `(d, alpha, sigma, lam)` -- `MATH-P08-calC-general-parameters`. The `t = 0`
  vanishing does generalize to every `alpha` on the Hermite parity `H_alpha(-eta) =
  (-1)^{|alpha|} H_alpha(eta)`, and that is the cheapest extension available; it is not taken here
  because item 15's parity is written against `witProfileOn` directly.
- Gate `C-5` of the blueprint was answered `C-5-A`: items 10-12 are stated at `alpha = 0` only,
  although they are true at general `alpha`. The general-`alpha` form is recorded as part of
  `MATH-P08-calC-general-parameters` rather than written now.
