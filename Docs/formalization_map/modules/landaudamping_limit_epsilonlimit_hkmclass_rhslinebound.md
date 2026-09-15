---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/RhsLineBound.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.RhsLineBound
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - velocity-moments
  - shear-product
  - bounds
---

# A crude sup bound on `eq:unreg-profile`'s right-hand side at a retained moment

## Main theorems

- `norm_gradVCoeff_le_of_sup` — `‖(∇_v f̂⁰)_{β,j}(0, ζ)‖ ≤ (‖ζ‖ + |β|)·C_{f⁰}` from a sup bound on the two retained equilibrium moments the bracket reads.
- `norm_unregProfileRhs_le_of_sup` — **the module's deliverable**: the right-hand side at a retained moment is bounded by the field's `ℓ¹` mass times `(‖η − t·k‖ + |β|)·(C_{f⁰} + C_a)`.

## Mathematical role

`HkmClass/EquationDeriv.lean` commutes `∂_t` with `∂_{η_i}` by a second-order Taylor estimate in
the velocity frequency, and the only analytic input that estimate needs is a bound on the
right-hand side two moments higher, uniform over the horizon and over a bounded set of velocity
frequencies. This module supplies it.

It supplies deliberately the **crude** bound and not a Gevrey one.
`JointRegularity/RhsDecay.lean` already proves the sharp `e^{−λ′⟨k,η⟩^s}` estimate at `α = 0`, but
the sharp estimate costs the shear-split bookkeeping twice over and generalizes to a nonzero moment
only at real expense — while the Taylor step needs no decay at all, only finiteness. The two inputs
are exactly the two majorants `HkmClass/RhsLineDeriv.lean` already asks for, so this module adds no
hypothesis to the packet.

The background term costs only one lattice slot, because the equilibrium's homogeneity collapses
the shear sum to `ℓ = k`; that is why both summands of the conclusion carry the same `ℓ¹` mass.

## Downstream users

`HkmClass/EquationDeriv.lean` (`hasDerivAt_moment_of_zeroth`'s `hRbd`), and through it
`HkmClass/MomentEquation.lean`.

## Compatibility notes

Nothing here is uniform in the lattice mode: the bound grows with `‖η − t·k‖`, and the consumer
fixes `k` before using it. It is stated separately from `RhsDecay.lean`'s Gevrey estimate precisely
so that a boundedness statement and a decay statement are not mistaken for one another.

## Deferred tasks

None.
