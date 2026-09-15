---
module_path: LandauDamping/Volterra/Resolvent/Scalars.lean
import_path: LandauDamping.Volterra.Resolvent.Scalars
namespace: GevreyScalarInequalities
dependency_layer: FunctionSpaces
status: production
source: p10-density-volterra-reduction
alignment:
  - label: lem:P10-sup-gevrey
    declaration: isGreatest_supGevrey
    status: proved
    divergence: the source's `s >= 1` sentences are `rem:P10-s-sharp` and are deliberately not
      formalized here; the Lean statement is the `0 < s < 1` closed form, which is the only
      regime any consumer uses.
  - label: eq:P10-sup-gevrey-use
    declaration: exp_gevrey_mul_exp_neg_le
    status: proved
    divergence: stated at `c >= 0` where `lem:P10-sup-gevrey` needs `c > 0`. This is a repair,
      not a weakening — the source applies the supremum lemma at `c = lambda-bar`, which
      `ass:P10-lambda` permits to be `0`, a case the closed form's `c > 0` hypothesis excludes.
  - label: lem:P10-sup-poly
    declaration: polyExpSup_le
    status: proved
    divergence: the Lean statement is the source's **inequality**, not the equation. The
      companion claim that `P(p,beta)` equals the supremum is **false** for `p < beta`
      (`rem:P10-P-not-sup`; at `p = 1`, `beta = 2` the supremum is `1` and `P = e/2`), so no
      declaration here states it and no later packet may quote `C_1`, `C_2` as sharp.
  - label: lem:P11-exp-poly
    source: p11-density-source-easy-terms
    declaration: exp_neg_le_expNegPolyConst_mul_rpow_neg
    status: proved
  - label: eq:P10a-step2
    source: p10a-resolvent-perturbative
    declaration: mul_exp_neg_le
    status: proved
    divergence: the supremum half only, as an inequality `t e^{-ct} <= (ec)^{-1}`; the source's
      display also carries the exponential split `e^{-lambda_0|k|t} = e^{-mu|k|t}e^{-nu|k|t}`,
      which is assembled at the single use site
      `Volterra.Resolvent.norm_kernP10_le_split` rather than stated here.
tags:
  - landau-damping
  - volterra
  - resolvent
  - gevrey
  - rpow
  - scalar-inequalities
  - promotion-candidate
---

# One-dimensional Gevrey and polynomial suprema (P10 Layer B.1)

## Main definitions
- `supGevrey` -- `eq:P10-sup-gevrey`'s closed form `Lambda(c,mu,s) = c(1-s)(cs/mu)^{s/(1-s)}`, the exact supremum of `c x^s - mu x` over `x >= 0`.
- `polyExpSupConst` -- `eq:P10-sup-poly`'s constant `P(p,beta) = max{1, (p/beta)^p e^{beta-p}}`, an explicit **upper bound** for `sup_{x >= 0} (1+x)^p e^{-beta x}`.

## Main theorems
- `supGevrey_def`, `polyExpSupConst_def` -- the two unfolding lemmas.
- `supGevrey_zero` -- `Lambda(0,mu,s) = 0`; the degenerate value that makes the `c >= 0` split legitimate.
- `supGevrey_nonneg` -- `Lambda(c,mu,s) >= 0` for `c >= 0`, `0 <= s <= 1`, `mu >= 0`.
- `rpow_le_weighted_tangent` -- the tangent-line/AM-GM core `x^s <= s theta^{s-1} x + (1-s) theta^s`, from which both halves of `lem:P10-sup-gevrey` follow.
- `rpow_mul_le_add_supGevrey` -- the upper-bound half `c x^s <= mu x + Lambda(c,mu,s)`, valid at `c >= 0`.
- `isGreatest_supGevrey` -- **`lem:P10-sup-gevrey`**: `Lambda(c,mu,s)` is the greatest element of `{c x^s - mu x : x >= 0}` for `c, mu > 0`, `0 < s < 1`.
- `exp_gevrey_mul_exp_neg_le` -- **`eq:P10-sup-gevrey-use`**: `e^{c x^s} e^{-2 mu x} <= e^{Lambda} e^{-mu x}`, the only form `lem:P10-kernel-major` consumes.
- `one_le_polyExpSupConst`, `polyExpSupConst_pos` -- the two positivity lemmas for `P(p,beta)`.
- `polyExpSup_le` -- **`lem:P10-sup-poly`**: `(1+x)^p e^{-beta x} <= P(p,beta)` for `p >= 0`, `beta > 0`, `x >= 0`.
- `gevrey_poly_budget_le` -- the arithmetic core of `lem:P10-kernel-major`: the four-way budget split `e^{-beta x} = e^{-beta x/2} e^{-beta x/4} e^{-beta x/8} e^{-beta x/8}` spent on the Gevrey gain and the two polynomial factors, retaining `e^{-(beta/8)x}`.

- `expNegPolyConst`, `expNegPolyConst_pos` -- **`lem:P11-exp-poly`**'s closed-form constant
  `(alpha/e)^alpha = alpha^alpha e^{-alpha}`, the maximum of `phi(y) = y^alpha e^{-y}` on
  `(0,infinity)`, attained at `y = alpha`; and its positivity for `alpha > 0`.
- `exp_neg_le_expNegPolyConst_mul_rpow_neg` -- **`lem:P11-exp-poly`** (P11 item 4): the
  exponential beats every real power, `e^{-y} <= (alpha/e)^alpha y^{-alpha}` for `alpha, y > 0`.
  No calculus -- taking logarithms turns the claim into `alpha log(y/alpha) <= y - alpha`, which
  is Mathlib's tangent-line bound `Real.log_le_sub_one_of_pos` scaled by `alpha`. The nearest
  landed statement, `AnalysisBase`'s `pow_mul_exp_neg_sq_profile_le`, is the half-integer-`alpha`
  Gaussian-exponent case; the general real-`alpha` `rpow` form was absent from both repositories.

- `mul_exp_neg_le` -- **`eq:P10a-step2`** (P10a item 3): `t e^{-ct} <= (ec)^{-1}` for `c > 0`,
  `t >= 0`, i.e. `sup_{t >= 0} t e^{-ct} = 1/(ec)` as an inequality. **Reused, not re-proved** --
  it is `exp_neg_le_expNegPolyConst_mul_rpow_neg` at `alpha = 1`, `y = ct`, where
  `expNegPolyConst 1 = 1/e`. The source proves it by calculus, from the critical point `t = 1/c`.
- `exp_neg_sq_le_exp_neg_linear` -- (P10a item 28) the Gaussian-versus-exponential comparison
  `e^{-x^2/2} <= e^{lambda_0^2/2} e^{-lambda_0 x}`, a completed square after taking logarithms.
  It is what lets a Gaussian background satisfy `ass:P10a-analytic` at **every** decay rate, with
  the closed-form constant `C_f0 = e^{lambda_0^2/2}`; the hypothesis `0 <= x` is not needed and is
  retained only because every call site supplies a norm.

## Mathematical role
Everything P10 needs about exponentials of real powers, isolated from the PDE. Two suprema and
one packaging lemma: `supGevrey` pays for the Gevrey gain `e^{lambda-bar x^s}` out of the
resolvent's exponential decay (this is the only place `s < 1` is used in the whole packet, and it
is used sharply); `polyExpSupConst` pays for the two polynomial factors `(1+x)^sigma` and
`(1+u)^b`; `gevrey_poly_budget_le` performs the split once so that `Transfer.lean` never sees an
exponent arithmetic step.

No Landau-damping object appears anywhere in this file -- no parameters, no lattice, no
multiplier. Every statement is about real numbers and `Real.rpow`.

## Downstream users
`Volterra.Resolvent.C0` and `transportedKernel_le` (`Transfer.lean`) are the only consumers;
through `C0` the constants reach `Cres` (`Bound.lean`) and every Layer-C bound.

## Compatibility notes
Written in namespace `GevreyScalarInequalities` -- the namespace `AnalysisBase` uses for
`AnalysisBase/FunctionSpaces/GevreyScalarInequalities.lean` -- so that the eventual promotion is a
textual move with no statement change. The nearest existing base declaration is
`GevreyGaussianScalar.rpow_le_mul_add_const`, an existential version of the first supremum with no
closed form; Mathlib has only the asymptotic `Real.isLittleO_pow_exp_atTop`.

## Deferred tasks
Promotion of every substantive declaration here to `AnalysisBase`, as one cross-repo unit:
`_formalization/deferrals.yaml#PROM-P10-scalars`. That entry was restated at the P10 landing --
its original `grep` trigger was firing on the declaration site rather than on a consumer, and the
promotion is deliberately not folded into a repo-local commit -- and **restated again at the P10a
landing**, whose items 3 and 28 (`mul_exp_neg_le`, `exp_neg_sq_le_exp_neg_linear`) enlarge the
inventory that entry enumerates.

`exp_neg_sq_le_exp_neg_linear` discharges the *(P0-analytic)* half of a Gaussian equilibrium's
hypotheses and nothing more; the Gevrey/moment half (`ass:P07-f0`) is untouched and the physical
Maxwellian witness stays open, `_formalization/deferrals.yaml#MATH-P07-maxwellian`.
