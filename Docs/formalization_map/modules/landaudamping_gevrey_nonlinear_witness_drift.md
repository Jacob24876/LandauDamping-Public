---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Drift.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Drift
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - integration-by-parts
  - differential-operators
  - schwartz-space
  - electric-field
---

# P08 Stage C slice S10 -- the drift layer: the `v`-flux gate and the integration by parts

The two remaining gated structures of `RegularizedVP.l2_skew_cancellation` are `VDecayFlux` (the
boundary flux at infinity in velocity) and `ShiftedDivIBP` (the shifted-divergence integration by
parts over one period box). This module discharges **both**, at the witness's drift field
`F(z,v) = E(z + t v)` and the packet's lift, at **arbitrary `t`**.

**No `alignment:` rows.** No labelled statement is formalized here; every blueprint item of this
slice carries `faithfulness: helper`.

## Main definitions

- `driftIndex` -- the index of the drift decomposition: one field mode and two profile modes.
- `driftMode` -- the position mode of the `i`-th term, `e + (l - l')`.
- `driftVel` -- the velocity factor of the `i`-th term, **as a Schwartz map**: field coefficient times transport chirp times `conj phi_{l'} . phi_l`.
- `driftTerm` -- the `i`-th term of the decomposition, a mode tensor Schwartz term.

## Main theorems

- `shiftedVelocityDeriv_mul` -- the Leibniz rule for `D_t = grad_v - t grad_z`, componentwise.
- `shiftedVelocityDeriv_finset_sum` -- `D_t` is additive over a `Finset` sum.
- `shiftedVelocityDeriv_pullback_mul` -- **V52, the annihilation**: the free-transport pullback of any differentiable field slides *inside* `D_t`.
- `normSqC_eq_conj_mul` -- `||u||^2` as a complex-valued function is `conj u . u`.
- `differentiable_boxLift_vel`, `differentiable_boxLift_pos` -- the packet's lift is differentiable in each block separately.
- `differentiable_normSqC_vel`, `differentiable_normSqC_pos` -- and so is its squared modulus.
- `ofReal_witEfield_sum` -- the field's two conjugate modes, written as a finite sum.
- `normSqC_boxLift_apply` -- the squared modulus of a packet's lift, mode by mode.
- `driftVel_apply` -- the velocity factor's pointwise formula.
- `drift_integrand_decomp` -- **the decomposition**: the drift integrand is a finite sum of mode tensor Schwartz terms.
- `norm_witEfield_le` -- the witness's field is bounded, uniformly on the whole cover.
- `tendsto_cocompact_toEuclid` -- the change of norm takes the cocompact filter to the cocompact filter.
- `Packet.tendsto_cocompact_boxLift` -- a packet's lift vanishes at infinity in velocity.
- `vDecayFlux_packet` -- **V55, `MainData`'s `hdecay`**.
- `integral_boxProd_re_driftTerm`, `integrable_boxProd_re_driftTerm` -- each term integrates to `0` in real part, and is integrable.
- `differentiableAt_driftTerm_vel`, `differentiableAt_driftTerm_pos` -- each term is differentiable in each block.
- `shiftedDivIBP_packet` -- **V56, `MainData`'s `hIBP`**, at arbitrary `t`.

## Mathematical role

**Why this is a product rule and not a divergence theorem.** `D_t = grad_v - t grad_z` annihilates
every function of `z + t v` -- the already-landed `shiftedVelocityDeriv_realTransport_eq_zero`,
which assumes nothing about the field beyond differentiability (`rem:P08-kinematics`).
Consequently `E_j(z+tv) . D_t,j Phi = D_t,j (E_j(z+tv) . Phi)`, which is
`shiftedVelocityDeriv_pullback_mul`: one line of calculus once the annihilation is in hand. What is
then integrated is a **total** `D_t`-derivative, and at packet data that object is a finite sum of
mode tensor Schwartz terms. **No Gauss-Green on a half-infinite domain is priced anywhere, and no
fundamental theorem of calculus is used on either leg** -- the velocity leg is Schwartz decay read
through the Fourier transform at frequency `0`, the position leg is mode orthogonality
(`Witness/Drift/Modes.lean`).

The decomposition has three inputs. The field contributes its two conjugate modes
(`ofReal_witEfield_sum`); each of those is split along the flow into a position mode times a
velocity chirp (`boxMode_transport`); and `||u||^2 = conj u . u` pairs the packet's modes as
`l - l'` with velocity factor `conj phi_{l'} . phi_l` (`normSqC_boxLift_apply`). Multiplying gives
one term per `(e, l', l)`, at position mode `e + (l - l')` and with a velocity factor that is again
Schwartz -- chirp times Schwartz times conjugate-Schwartz.

`vDecayFlux_packet` is a squeeze: the field is a trigonometric polynomial hence bounded uniformly
(`norm_witEfield_le`), and `||u||^2` tends to `0` along the cocompact filter because each velocity
fibre is Schwartz. No property of `t` is used.

## Downstream users

None yet; slices S11-S12 of the P08 nonvacuity programme are the consumers. Together with
`Witness/Descent.lean` this closes the four gated structures of
`RegularizedVP.l2_skew_cancellation` at packet data: `ZPeriodicLift` (S7), `LiftL2Transport` (S9),
`VDecayFlux` and `ShiftedDivIBP` (here).

## Compatibility notes

**`t` is free, and the fallback was not taken.** Gate **G-T(a)**: every statement is at an
arbitrary real `t`, of either sign and any size. Nothing in the module inspects the size of `t` --
it enters the velocity leg only through the chirp `e^{i t <l,v>}`, a temperate multiplier, and the
position leg only as the scalar in front of `i m_j`. The blueprint's fallback **G-T(c)** (keep `t`
free but carry `hIBP` as an assumed field) is therefore **not** used: `shiftedDivIBP_packet` is a
theorem. The withdrawn G-T(b) (`t = 0`) was not available and is not used either.

**`shiftedDivIBP_packet` carries `0 < d`**, inherited from `Witness/Descent.lean`'s
`fundamentalDomain_ae_eq`. At `d = 0` the `Pi`-order interval `Set.Ico 0 (fun _ => 2 pi)` is empty,
so `RegularizedVP.fundamentalDomain 0 P` is empty and the identity's left-hand side is `0` for
reasons that have nothing to do with the mathematics. The approved blueprint's V56 does not carry
the hypothesis; see that module's page for the measurement. `vDecayFlux_packet` needs no such
hypothesis.

The decomposition is indexed by a single `Finset` on a triple product rather than by three nested
sums. That is not cosmetic: it turns the term-by-term integration into **two** applications of
`MeasureTheory.integral_finset_sum` (over components and over the index) instead of four.

`shiftedVelocityDeriv_finset_sum` is a general fact about `CoordSobolev.shiftedVelocityDeriv` with
no Landau-damping content; it lives here because the slice needed it, and travels with the
`PROM-P08-base` batch.

**`coordDerivX_mul` is no longer declared here.** It was **moved** (2026-08-14) to
`Base/CoordSobolev/LeibnizProduct.lean` and generalized from `C` to an arbitrary real normed algebra
(`[NormedRing A] [NormedAlgebra R A]`), because the general multi-index Leibniz rule landing there
needed exactly it -- the proof is the same one, with `HasFDerivAt.mul'` in place of
`HasFDerivAt.mul` since `A` is not assumed commutative. `shiftedVelocityDeriv_mul` now calls
`CoordSobolev.coordDerivX_mul` twice (same explicit arity, so the call sites changed only by
qualification), and this module gained
`import LandauDamping.Base.CoordSobolev.LeibnizProduct`. The promotion claim moved with the
declaration: it leaves `PROM-P08-base`'s pile and travels with `M-batch`/`M-4-pile`, so the two
piles do not double-count. The `l2`-carrier sibling `CoordSobolev.euclidCoordDerivX_mul`
(`Separable.lean`, at `C`) is unchanged and was not merged into it.

## Deferred tasks

None. `MATH-P08-drift-imaginary-gate` is **touched and not fired**: the imaginary half of
`lem:P08-drift` is supplied by `Witness/Descent.lean`'s `liftL2Transport_const_mul_of_isBoxLift`,
not needed here.
