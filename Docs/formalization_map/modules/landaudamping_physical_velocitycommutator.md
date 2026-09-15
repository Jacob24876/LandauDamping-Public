---
module_path: LandauDamping/Physical/VelocityCommutator.lean
import_path: LandauDamping.Physical.VelocityCommutator
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - velocity-moments
  - uniqueness
  - physical-side
---

# The velocity-moment commutator at every order

## Main theorems

- `exists_smulRight_clm` — the `smulRight` pairing as a single continuous linear map of norm at
  most the functional's, isolated because `ContinuousLinearMap.smulRightL` is stated on
  `StrongDual`.
- `norm_mul_iteratedFDeriv_le_of_linear` — **the one inequality everything rests on**: for a
  continuous *linear* scalar, the weighted norm of an iterated derivative is at most the norm of
  the derivative of the weighted function plus an order-times-lower-derivative remainder, for any
  real normed codomain.
- `coordProjSndR`, `coordProjSndR_apply`, `norm_coordProjSndR_le`, `smul_physMoment_eq` — the
  `i`-th velocity coordinate as a real linear functional of norm at most `1`, whose product with
  a moment is the neighbouring moment.
- `coordAbs_mul_norm_iteratedFDeriv_physMoment_le` — the commutator at a moment.
- `memLp_and_toReal_le_of_two_pieces` — the two-piece `L²` combination each induction step needs.
- `exists_bound_coordPow_mul_norm_iteratedFDeriv` — **the deliverable**: the `L²` bound on the
  coordinate-power-weighted derivative of a moment against `physHkEllNorm K L u`, with the
  constant bound **before** `u`.

## Mathematical role

`Limit.MemPhysHkEll K L u` controls **derivatives of moments**; every `L¹` passage on
`Q_d × ℝ^d` is Cauchy–Schwarz against the negative velocity weight and so needs **moments of
derivatives**. In the position direction the two coincide (a position derivative commutes with a
velocity weight); in the velocity direction the gap is the commutator of multiplication by `v_i`
with differentiation. `Physical/ClassVelocityStep.lean` closed the case of one derivative; this
module closes every order.

Two features make the proof short. **No Leibniz identity is needed** — Mathlib has only a norm
bound for the iterated derivative of a product, and it points the wrong way (it dominates the big
moment by the small one); the induction instead peels a single `fderiv`, where `HasFDerivAt.smul`
*is* an identity. **No curry isomorphism appears** — the step runs at the norm of
`iteratedFDeriv ℝ m (fderiv ℝ w)`, which `norm_iteratedFDeriv_fderiv` equates to the norm of
`iteratedFDeriv ℝ (m+1) w`, so the scalar is never commuted past
`continuousMultilinearCurryLeftEquiv` (stated `ℝ`-linearly, which would have needed its own
lemma).

The codomain is generalized and taken in the **same universe** as the domain, because the
induction replaces the codomain by the space of continuous linear maps into it at each step. The
scalar is **real**-valued so that `ContinuousLinearMap.smulRightL`, stated only over the scalar
field, applies.

The `L²` bound itself is an induction on the **weight power**: each step spends the commutator
once, and both remainders are the statement one power lower — one at the neighbouring moment
(which is why the budget reads `|β| + s ≤ L`), one at one derivative less.

## Interval and regime

Every `d`, every pair of orders `K, L`, every `m ≤ K`, every weight power `s` and multi-index `β`
with `|β| + s ≤ L`. Nothing here mentions the Vlasov equation, a field, or Landau damping.

## Downstream users

`LandauDamping/Physical/ClassVelocityBounds.lean`.

## Deferred tasks

- `norm_mul_iteratedFDeriv_le_of_linear` carries no Landau-damping content and is a promotion
  candidate to `AnalysisBase` if a second consumer appears outside this layer.
- No `sorry`, no `admit`, no custom `axiom`.
