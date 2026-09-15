---
module_path: LandauDamping/Limit/Existence/Barrier/ConjSymmetry.lean
import_path: LandauDamping.Limit.Existence.Barrier.ConjSymmetry
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20
  - barrier
  - realness
  - existence-theory
---

# `LandauDamping/Limit/Existence/Barrier/ConjSymmetry.lean`

P20 barrier: **the vector field of `eq:reg-profile` is equivariant for conjugate reflection**.

This is what the blueprint's §5 left open — *"whether conjugate symmetry of `w` itself must be
hypothesised or can be propagated from `c_in`"* — resolved in favour of propagation. Item 7
(`lem:P00-L2`) requires the solution to be conjugate-symmetric, and the barrier's quantified `w`
carries no such hypothesis; the only route is to observe that the **reflected** field
`(Cw)(t)(k,eta) = conj(w(t)(-k,-eta))` solves the same Duhamel problem with the same datum, and then
to invoke uniqueness.

## Main definitions

- `conjRefl` — the involution `(Cc)(k,eta) = conj(c(-k,-eta))`, whose fixed points are the
  conjugate-symmetric fields.

## Main theorems

- `conjRefl_apply`, `conjRefl_conjRefl` — the defining equation and the involution property.
- `conjRefl_eq_iff` — conjugate symmetry is exactly being a fixed point of `C`. The pointwise
  spelling is the one item 7 consumes; the operator spelling is what the equivariance statements
  produce.
- `Jeps_conjRefl` — the heat regularizer commutes with `C`, by the `xi |-> -xi` change of variables
  licensed by the evenness of `Theta_eps` and `Pi_eps`.
- `densityTrace_conjRefl` — the density trace is equivariant, the on-line evaluation `eta = t.l`
  following the sign of the mode.
- `fieldCoeff_conjRefl` — the regularized field coefficient is equivariant, from `hWconj` alone.
- `Seps_conjRefl` — the Gaussian multiplier commutes with `C`, its symbol being real and even.
- `dtSymbol_neg_neg` — the streaming symbol reflects to its own conjugate.
- `dtMul_conjRefl` — hence multiplication by it commutes with `C`.
- `shearDot_conjRefl` — **the one genuinely new step**: the shear product is equivariant, which
  needs the reindexing `l |-> -l` of the mode `tsum` and the pull-out of the conjugation.
- `regBg_conjRefl`, `regQuad_conjRefl` — the two halves of the vector field.
- `regProfileRhsZero_conjRefl` — **the identity the uniqueness argument needs**:
  `R_eps[f0](t, Cc) = C(R_eps[f0](t, c))` for every `c`.

## Mathematical role

`Gevrey/Nonlinear/Cancellation/Realness.lean` proves that `S_eps`, `J_eps`, `rho_eps` and `E_eps`
**preserve** conjugate symmetry: a fixed point of `C` is mapped to a fixed point of `C`. That is not
what the uniqueness argument needs. To know that `Cw` solves the equation one needs the operator
identity for **every** `c`, i.e. *equivariance*. Equivariance implies preservation and not
conversely, and every landed statement in `Realness.lean` is the weaker one, so the chain is re-run
here in the equivariant form. The proofs are the same computations, plus the shear reindexing, which
is new because `Limit.shearDot` is a `tsum` over the lattice rather than a finite sum.

## Compatibility notes

- **Nothing analytic is assumed anywhere in the module.** No integrability, summability, continuity,
  decay or envelope hypothesis appears: every statement is exact algebra plus two measure-preserving
  changes of variables. Where an integral or a `tsum` diverges both sides take the same Mathlib junk
  value, because the reflection is measure preserving and `star` is continuous. In particular there
  is **no** `0 < eps` and no sign condition on `t`.
- **`MATH-P08-Wreal`'s seventh consumer, in that register entry's own count.** `hWconj`
  (`W-hat(-l) = conj(W-hat(l))`) is strictly weaker than the `W-hat` real *and* even of `Nonlinear.fieldCoeff_conjSymmetric`, and is the form
  `Limit.bareFieldCoeff_conj` and the whole P15a cancellation chain carry. It is still not part of
  `ass:P00-potential`.
- The equilibrium's zeroth moment is asked to be conjugate-symmetric, which is the same fact for
  `f0` and the second and last hypothesis of the module.
- No `alignment:` rows: the source asserts the realness of the regularized field in one clause and
  gives it no label; `MATH-P08-Wreal` records that, and this module is the operator-level form of
  the same fact. `source:` is set because the module exists to discharge item 7's hypothesis inside
  `prop:P00-continuation`.

## Downstream users

`Limit/Existence/Barrier/Main.lean` — `Limit.conjSymmetric_of_duhamel`, which combines
`regProfileRhsZero_conjRefl` with `Limit.duhamel_unique_long`.

## Deferred tasks

- `MATH-P08-Wreal` — gains its seventh consumer here and is still not added to
  `ass:P00-potential`; carried as an explicit hypothesis throughout.
