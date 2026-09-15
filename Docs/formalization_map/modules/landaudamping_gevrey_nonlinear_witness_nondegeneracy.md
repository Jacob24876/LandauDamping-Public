---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Nondegeneracy.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Nondegeneracy
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - gaussian
  - transport
  - sobolev-gevrey-weight
  - commutator
---

# P08 Stage C slice S13b -- the datum's objects are nondegenerate

`Witness/Data.lean` writes the datum's forty-five objects down and `Witness.lean` assembles them
into a term of `Nonlinear.MainData`. **None of that rules out the all-zero datum**, which
satisfies `MainData` as well. This module proves the objects are what they are supposed to be:
nonzero, moved by the two operators that are supposed to move them, and -- the clause that answers
the reason the previous witness design was declined -- **`B L w_alpha != L B w_alpha`, so the
commutator of `eq:P08-decomp` is not structurally forced to zero.**

## Main definitions

- `etaStar` -- the frequency at which the transport's pairing factor is `|l0|^2`.

## Main theorems

- `ne_neg_self_of_ne_zero`, `three_notMem_witS` -- the mode-set arithmetic that isolates one field mode at `k = 2 l0`.
- `latticeToEuclidean_two`, `latticeNorm_two_sq` -- the doubled mode.
- `toSchwartz_witG_ne_zero`, `toVel_witG_ne_zero` -- the regularized base profile is nowhere zero.
- `toVel_witWw_ne_zero`, `exists_toSchwartz_witWw_ne_zero` -- `w_gamma = v^gamma S_eps f` is nonzero, read on the velocity side.
- `inner_etaStar`, `toSchwartz_witLg_ne_zero` -- the transport does not annihilate the regularized profile.
- `exists_nondegenerate_frequency` -- **a frequency at which the pairing, the weight gap and the profile are simultaneously nonzero**.
- `one_lt_sobolevGevreyWeight`, `sepsSymbol_ne_one` -- the two symbols that must not be the identity.
- `toSchwartz_witBLw`, `toSchwartz_witLBW` -- the two halves of the commutator, in closed form at the isolated mode.
- `witBase_elt_ne_zero`, `witG_elt_ne_zero`, `witLg_elt_ne_zero`, `witBW_elt_ne_zero`, `witBvaSepsLg_elt_ne_zero`, `witLBW_elt_ne_zero` -- the six objects that must be nonzero.
- `witSepsLg_elt_ne_witLg_elt`, `witBW_elt_ne_witWw_elt` -- `S_eps` and `B` act nontrivially.
- `witBLw_elt_ne_witLBW_elt` -- **`B L w_alpha != L B w_alpha`**.
- `exists_witBFw_elt_ne_zero` -- `V` has content.

## Mathematical role

**The mode `2 l0`, and why it is the right place to look.** `Packet.transport` shifts the profile's
mode set by the field's mode set `{l0, -l0}`, and at `k = 2 l0` exactly one summand survives:
`k - l0 = l0` is in the profile mode set `{0, +-l0, +-2 l0}` while `k + l0 = 3 l0` is not
(`three_notMem_witS`, which is where `l0 != 0` is spent). What is left is a single explicit
product, and every factor of it is nowhere zero (`sepsSymbol`, `sobolevGevreyWeight`), a nonzero
constant (`-i l0_j`, the descent scalars), an affine function of the frequency, or the one factor
that must be handled on the velocity side -- the `v^alpha` monomial.

**The commutator clause, and its one quantitative step.** `B L w_alpha` and `L B w_alpha` carry the
*same* pairing factor and the *same* profile factor at `2 l0`; they differ only in where the
Sobolev-Gevrey weight is evaluated, at `(2 l0, eta)` against `(l0, eta - t l0)`. Their mixed
brackets differ by

`|l0|^2 (3 - t^2) + 2 t <eta, l0>`,

a **nonconstant** affine function of the radial parameter when `t != 0`, and the positive constant
`3 |l0|^2` when `t = 0`; either way it is nonzero along a punctured line, and
`rpow_mul_exp_strictMono` turns "the brackets differ" into "the weights differ". That is the only
place `0 < sigma + 1` and `0 <= lam` are used.

**Where each hypothesis is spent.** `l0 != 0` isolates the field mode and gives `V` a nonzero
component; `eps != 0` is exactly what makes `S_eps` move `L g` (at `eps = 0` the symbol is `1`);
`0 < sigma + 1` and `0 <= lam` make the weight strictly increasing in the mixed bracket. **None of
them is a hypothesis of `witnessMainData`**, which stays free in `sigma` and `lam` -- that freedom
is why Stage B exists. `t` is arbitrary, of either sign and any size.

## Downstream users

`Witness.lean`'s `witness_nondegenerate` and `exists_mainData_nondegenerate`.

## Compatibility notes

**The approved blueprint's V62 sketch is refuted here and repaired.** That sketch proves each
clause by a *point evaluation of `srcCoeffIntegral` at `eta = 0`* with base profile `mu = 1`. That
is false at general `alpha`: `v^gamma f` has Fourier profile `d^gamma_eta` of a Gaussian, which
**vanishes at the origin** for `gamma != 0`, so only `alpha = 0` is the point evaluation the sketch
assumes. The repair is `GaussProfile.toVel_monomialMul_ne_zero` plus
`exists_nondegenerate_frequency`: the monomial is read on the velocity side and the explicit
factors are moved onto it by a line perturbation.

**Every clause holds at every multi-index**, so no `alpha in multiIndexLeDeg d m` hypothesis
appears; the blueprint's V62 carries one.

## Deferred tasks

- **CLOSED 2026-08-09 by slice S13c: the `S^in` clause is proved.** This bullet previously read
  "**The `S^in` clause is not proved.** The approved blueprint's V62 also asks for
  `for all beta != 0 with beta <= alpha, TinB beta (alpha - beta) != 0`. Its coefficient is a
  product of **two** derivatives of Gaussians in the frequency ... What is missing is exactly 'a
  nonzero multi-index derivative of a Gaussian is nonzero on a dense set', i.e.
  Hermite-polynomial root counting, which no slice has built." The first two sentences were right
  and the last was wrong twice over: the identity tying `hermitePoly` to
  `euclidCoordDerivFamily` had been built at slice 3b (`euclidCoordDerivFamily_sepsSymbol`), and
  no density statement is needed -- a single line suffices, because
  `exists_ne_zero_of_perturb` asks for nonvanishing *along a line*, not on a dense set. The clause
  is `Witness/HermiteNonvanishing.lean`'s `witTinB_elt_ne_zero` and it holds at every `beta` and
  `gamma`. <!-- MATH-P08-witness-Sin-nondegenerate -->
- `MATH-P08-decomp-nonvacuity` is **closed with it**, by construction, exactly as its own
  amendment demanded. The bullet that stood here said it was "**restated, not closed**; its
  restated trigger asks for exactly that clause" -- that trigger is now paid.
  <!-- MATH-P08-decomp-nonvacuity -->
- `calC != 0` -- the *pairing* `<B w_alpha, [B,L] w_alpha>` -- is not proved here and is refused
  and filed. It is the only thing about this datum that remains open.
  <!-- MATH-P08-witness-calC-nonzero -->
