---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Data.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Data
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - gaussian
  - sobolev-gevrey-weight
  - electric-field
  - conjugate-symmetry
---

# P08 Stage C slice S11 -- the datum

`Nonlinear.MainData` names about forty-five objects of `CylinderL2 d d` and ties them by four
shapes of naming equation. This module writes each of them down, as a finite-mode Gaussian packet
built from **one** base packet by the closure constructors of slices S6 and S11b. Slice S12
assembles them into a term of `MainData`.

**No `alignment:` rows.** No labelled statement is formalized here; the labels this layer serves
(`thm:P08-main`, `prop:P08-decomp`) carry their rows on `Gevrey/Nonlinear/Witness.lean`'s page.

## Main definitions

- `witSepsSym`, `witSepsDerivSym` -- the regularizer symbol and its `eta`-derivatives, as packet multipliers.
- `witS` -- the profile mode set `{0, +-l0, +-2 l0}`.
- `unitProfile`, `zeroProfile` -- the constant symbols `1` and `0` as Gaussian profiles.
- `witBase` -- **the base packet** `f_eps(t)`: the plain Gaussian on each mode of `S`, zero off it.
- `witWdecay` -- **the datum's Fourier potential**, the indicator of `{l0, -l0}`; see the compatibility note.
- `descendScalarC`, `upliftScalarC` -- the forced `(2 pi)^{d/2}` and its inverse, as complex scalars.
- `witG`, `witLg`, `witSepsLg`, `witUu`, `witBuu`, `witSepsu`, `witBSepsu` -- the regularized profile, its transport, and the monomial and weight images of the profile.
- `witWw`, `witBW`, `witLw`, `witBLw`, `witUliftPacket`, `witLBW` -- the `w_gamma` chain, both halves of the commutator, and the rescaled packet whose lift is `MainData`'s `ulift`.
- `witDtg`, `witDtwEl`, `witDtBW`, `witFw`, `witBFw` -- the `D_t` images and the field-multiplied objects.
- `witVaLg`, `witBvaLg`, `witSepsBvaLg`, `witVaSepsLg`, `witBvaSepsLg` -- the `v^gamma L g` chain.
- `witTout`, `witToutB`, `witTin`, `witTinB`, `witTBLw`, `witTBFw` -- the symbol images of `S^out` and `S^in`.

## Main theorems

- `witSepsSym_apply`, `hasTemperateGrowth_witSepsSym`, `hasTemperateGrowth_witSepsDerivSym` -- the two symbols are temperate multipliers.
- `witSepsSym_neg` -- the regularizer symbol is conjugate-symmetric, which is what carries realness through `S_eps`.
- `zero_mem_witS`, `self_mem_witS`, `neg_mem_witS_of_mem`, `neg_mem_witS` -- the mode set contains `0` and `l0` and is closed under negation.
- `witBase_S`, `witBase_Φ` -- the base packet's data.
- `witBase_Real` -- **the base packet is conjugate-symmetric**.
- `toSchwartz_witBase`, `toSchwartz_witBase_ne_zero` -- its coefficient at a mode of `S` is the plain Gaussian, which vanishes nowhere.
- `fieldSymbol_witWdecay` -- **the finitely-supported potential generates the same field as the constant one**, because an indicator is idempotent.
- `summable_norm_fieldSymbol_witWdecay` -- `MainData`'s `hE`.
- `witWdecay_im`, `witWdecay_neg` -- the potential is real and even (`MATH-P08-Wreal`).
- `norm_witWdecay_le` -- **the decay hypothesis `thm:P08-main` requires**, at any `C_W` large enough for the single mode `l0`.
- `descendScalarC_def`, `descendScalarC_ne_zero`, `descendScalarC_mul_upliftScalarC`, `conj_upliftScalarC` -- the two normalization scalars are inverse, and the second is real.
- `witG_Real`, `witWw_Real`, `witBW_Real`, `witUliftPacket_Real` -- the realness chain from the base to `MainData`'s lift.

## Mathematical role

**The mode set is not minimal on purpose**, and each of the three reasons is a separate measured
fact. A single mode is annihilated by `Packet.inner_elt`'s orthogonality, because the transport
shifts modes by the field's mode set `T = {l0, -l0}` and `0` is not in `T`. A mode set not closed
under negation cannot be `Packet.Real`, and `MainData`'s `hureal` needs realness. And `+-2 l0`
keeps the transport's image partly inside `S` in **both** directions, which is what keeps `V` and
`S^out` alive alongside the commutator term.

**The width ladder is finite and short.** `Packet.mulSymbol`, `Packet.dt` and `Packet.velMul`
preserve the width; `Packet.weight` and `Packet.transport` each halve it; and no chain of
`MainData` applies more than one weight and one transport. So every object is a packet at `tau`,
`tau/2` or `tau/2/2`, the types line up without any width-relaxation lemma, and the blueprint's
V58 (`wit_width`, a `GaussProfile.mono` normalization) is **not needed and not built**.

**The two normalization scalars are forced, not chosen.** `MainData`'s `hBw` forces
`descend . uplift = 1` and `LiftL2Transport` forces `uplift^2 (2 pi)^d = 1`, whose unique solution
is `(2 pi)^{d/2}` and `(2 pi)^{-d/2}`. `witUliftPacket` carries the second and `Witness.descend`
carries the first; `witLBW` carries both, because `hLBw` reads `L B w_gamma` through the descent
of the skew integrand at the rescaled lift.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Witness/Assemble.lean` and
`LandauDamping/Gevrey/Nonlinear/Witness.lean`.

## Compatibility notes

**The datum's potential is `witWdecay = witRho l0`, not slice S8's `witW = 1`, and this is a
measured correction to the approved blueprint.** `thm:P08-main`
(`Nonlinear.nonlinear_commutator_estimate`) requires `||What(l)|| <= C_W |l|^{-(1+gamma_W)}` for
every nonzero `l`, with `C_W` **uniform in `l`**. The constant potential fails that for every
`C_W` and every `gamma_W >= 1`: the right side tends to `0` and the left is `1`. The blueprint's
V61 -- one line, `exact nonlinear_commutator_estimate (witnessMainData ...) ...` -- is therefore
**unavailable at the constant potential**, and the hypothesis was never checked against V45's
choice. The repair costs nothing, because the field only ever sees the product `What . rhohat` and
`rhohat` is already the indicator of `{l0, -l0}`: `fieldSymbol_witWdecay` proves the field is
unchanged, so every statement of slices S8 and S10 stands as written and only the datum's `W`
field moves. No landed Lean statement was edited.

Arbitrary `d`, `m`, `eps`, `sigma`, `lam`, `t`, arbitrary positive `tau` and arbitrary `l0`; the
only parameter restriction is `0 <= s < 2`, inherited from `AnalysisBase`'s Schwartz-membership
range for the Sobolev-Gevrey weight times a Gaussian.

## Deferred tasks

None of this module's own. What it does not supply, and what `Gevrey/Nonlinear/Witness.lean`'s
page records, is the nondegeneracy of the datum.
