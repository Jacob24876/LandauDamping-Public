---
module_path: LandauDamping/Volterra/Resolvent/Witness.lean
import_path: LandauDamping.Volterra.Resolvent.Witness
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10-density-volterra-reduction
alignment:
  - label: eq:P10-witness
    declaration: KernW
    status: proved
    divergence: the kernel half of the witness pair, `K(t,k) = beta e^{-alpha t}` with
      `beta = |k|^{-1}` and `alpha = |k|^{-1} + gamma |k|`, complex-valued via the real
      coercion.
  - label: eq:P10-witness
    declaration: ResW
    status: proved
    divergence: the resolvent half, `R(t,k) = beta e^{(beta-alpha)t} = |k|^{-1} e^{-gamma|k|t}`;
      the source's two spellings are identified here by the exponent identity, not asserted.
  - label: prop:P10-nonvacuity
    declaration: nonvacuity
    status: proved
    divergence: the decay clause holds with `C_R = 1` and with **equality**, and the resolvent
      identity holds at every nonnegative time rather than merely almost everywhere; both are
      stronger than the source asks. The nondegeneracy conjunct is stated for every time and every
      nonzero mode.
tags:
  - landau-damping
  - volterra
  - resolvent
  - nonvacuity
  - witness
---

# Non-vacuity of the resolvent hypothesis bundle (`prop:P10-nonvacuity`)

## Main definitions
- `KernW` -- **`eq:P10-witness`**, kernel: `K(t,k) = |k|^{-1} e^{-(|k|^{-1} + gamma|k|)t}`.
- `ResW` -- **`eq:P10-witness`**, resolvent: `R(t,k) = |k|^{-1} e^{-gamma|k|t}`.

## Main theorems
- `KernW_def`, `ResW_def` -- the two unfolding lemmas.
- `witness_scalar_ident` -- the whole computation as a statement about two positive reals, proved by the fundamental theorem of calculus for the primitive of the decaying exponential.
- `ResW_mul_KernW` -- the collapse of the witness product into a function of the evaluation time times a function of the integration variable, which is what makes the integral elementary.
- `ResW_ident_apply` -- the resolvent identity for the witness pair, at every nonnegative time.
- `nonvacuity` -- **`prop:P10-nonvacuity`**: `ResDecay` with `C_R = 1`, `ResIdent`, and the nondegeneracy `K(t,k) != 0` for every nonzero mode.

## Mathematical role
`ass:P10-resolvent` is a hypothesis bundle. Without an inhabitation theorem, every Layer-A and
Layer-C statement in this subtree is conditional on something no object is known to satisfy, and
the packet closes nothing. This module supplies the inhabitation, with the exponents collapsing
because `alpha - gamma|k| = beta`; the residual of the identity is exactly `0`.

The **nondegeneracy conjunct is part of the statement, not a remark** (`it:nonvacuity`).
`run_acceleration.md` section 7 measured that an inhabitation without one closes nothing -- the
all-zero datum satisfied P08's 134-field bundle twice. The degeneracy this design is specifically
suspected of is `f_0 = 0` implying the kernel and the resolvent both vanish identically, which
inhabits the bundle and collapses `prop:P10-volterra` to the tautology `rho = H`. The conjunct
that rules it out is that the kernel does not vanish.

At `d = 0` the punctured lattice is empty and all three clauses are vacuously true; nothing is
claimed falsely, and no hypothesis `d >= 1` is needed.

## Downstream users
None; this is a terminal witness. It is the object a reader should instantiate to check that
`Bound.lean`'s and `Reduction.lean`'s hypotheses are satisfiable.

## Compatibility notes
The witness cannot be a `Volterra.ModelKernelBound` kernel: that predicate forces `K 0 k = 0`,
while `eq:P10-witness` has `R(0,k) = |k|^{-1}` nonzero. That is the mechanical reason the P10
subtree does not reuse the Gaussian-kernel chain, recorded in full on `Transfer.lean`'s page.

## Deferred tasks
This establishes that the **bundle** is inhabited. It does **not** establish that the witness
kernel is of the form `def:P10-Kern` for any equilibrium -- that is the Penrose question, and it
is filed with the search establishing that no such equilibrium is available in this repository:
`_formalization/deferrals.yaml#MATH-P10-penrose`.
