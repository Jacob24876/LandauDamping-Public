---
module_path: LandauDamping/Limit/Existence/Envelope.lean
import_path: LandauDamping.Limit.Existence.Envelope
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-potential-decay
    declaration: latticeNorm_mul_norm_W_le
    status: proved
  - label: lem:P00-field-bound
    declaration: norm_fieldCoeff_le_of_envBound
    status: partial
    divergence: "The coefficient-side counterpart of the label. The label bounds
      `sup_t ||F_eps[f](t)||_{W^{N,infty}}` by `C_{eps,N,T} ||f||_{L^2}`; this bounds the single
      coefficient `||F_eps[c](t,l)_j||` by `C_W . S` where `S` is a POINTWISE WEIGHTED ENVELOPE of
      the datum, not its `L^2` norm. Stronger in one respect (the constant is `eps`-free and
      `t`-free), weaker in another (no `W^{N,infty}` derivative control, and the hypothesis is a
      sup bound rather than an `L^2` bound)."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - envelope
---

# `LandauDamping/Limit/Existence/Envelope.lean`

P20 Layer D, part 1: the **pointwise weighted envelope** and its calculus.

Blueprint section 0.5, first bullet: the endgame's sketch of the hand-rolled Picard iteration says
"the limit is a genuine function so `heqn`'s pointwise form is reached directly", and that is true
*only if the iteration converges pointwise in `(k, eta)`*, which an `xlowNorm` contraction does not
give. `Limit.RegProfileSolution.heqn` is a pointwise `HasDerivAt` in `(k, eta)`, so the iterate
class must carry a pointwise envelope. This module is that envelope.

## Main definitions

- `EnvBound` — blueprint item 19's `henv` field at one time and one multi-index:
  `<k,eta>^{q0} . ||c(k,eta)|| <= S`. A `Prop`, not a norm, because the supremum need not be
  attained or even finite for a general coefficient field and `iSup` would take a junk value.
- `regModes` — `Pi_eps`'s support as a `Finset`. Proof irrelevance makes it independent of which
  proof of `0 < eps` is supplied.
- `regModeWeight` — `Lambda_eps(q0,t) = sum over supp Pi_eps of <l, t.l>^{q0}`, the constant the
  Peetre split leaves behind. Finite **only** because of `Pi_eps`.

## Main theorems

- `nonneg`, `norm_le`, `mono`, `zero`, `sub`, `add`, `sub'`, `const_mul`, `mono_order` — the
  algebra of `EnvBound` (all in the `EnvBound` namespace).
- `mul_exp_neg_sq_le_one` — `x . e^{-x^2} <= 1`, from the tangent bound `1 + y <= e^y`.
- `mul_exp_neg_sq_le_inv` — the pointwise Gaussian gain `u . e^{-eps^2 u^2} <= eps^{-1}`.
- `bracket_mul_sepsSymbol_le` — **`<k,eta> . sigma_eps(k,eta) <= eps^{-1}`**: the Gaussian symbol of
  `S_eps` pays for exactly one power of the mixed bracket. This is the pointwise counterpart of
  `Limit.sepsGainConst` at `N = 1`, and the mechanism has no `eps = 0` analogue.
- `mem_regModes_iff`, `fieldCoeff_eq_zero_of_not_mem_regModes` — the support characterisation.
- `regModeWeight_nonneg`, `regModeWeight_le_of_abs_le` — the mode weight is nonnegative and
  nondecreasing in the horizon, stated at `|t| <= T` so that one constant serves on the **two-sided**
  interval `[-T, T]` (which `RegProfileSolution.heqn` needs, since it asks for a two-sided
  derivative at `t = 0`).
- `abs_lattice_coord_le`, `one_le_latticeNorm` — two lattice facts the potential bound needs.
- `latticeNorm_mul_norm_W_le` — `ass:P00-potential` spends its whole decay on the field's `|l|`
  prefactor: `|l| . ||W(l)|| <= C_W`, `eps`-free and `t`-free.
- `integral_thetaepsHeat_shift` — the heat kernel has unit mass after the shift.
- `norm_Jeps_le_of_envBound` — `||J_eps c(k,eta)|| <= S`, with constant `1`. **No measurability, no
  `L^2` hypothesis, no `MixedCoeffL2`**.
- `norm_fieldCoeff_le_of_envBound` — the field coefficient is bounded by the envelope, uniformly in
  the mode, the component and the time.

## Mathematical role

The envelope is what replaces the `Jeps`-side regularity bundle
(`hJvel`/`hJreg`/`hJL2`/`hJfin`) that `Limit.regField_modeSums_le` consumes. Those four slots rest on
a `Jeps` convolution calculus that this repository retired (`FiberSobolev/ConvSmoothness.lean`'s
disposal note prices the replacement at 400-600 lines and records that `contDiff_convKernel` needs
`Integrable S` where `MixedCoeffL2` gives only `L^2`), and no lemma anywhere constructs an `S3RegX`
from anything concrete. The envelope route needs none of it.

## Downstream users

`Limit/Existence/EnvelopeShear.lean` and everything above it.

## Compatibility notes

- The `EnvBound` order is `Real.rpow`, matching `CylinderFourier.sobolevWeight`.
- `regModes` and `regModeWeight` take the positivity proof as an argument; Lean 4's proof
  irrelevance makes them behave like plain constants.

## Deferred tasks

`MATH-P20-envelope-not-xlow` records why the contraction closes here rather than in
`Limit.xlowNorm`, and what would have to land for the `X_low` route to become available.
