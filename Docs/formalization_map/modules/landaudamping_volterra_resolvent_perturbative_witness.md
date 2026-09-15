---
module_path: LandauDamping/Volterra/Resolvent/Perturbative/Witness.lean
import_path: LandauDamping.Volterra.Resolvent.Perturbative.Witness
namespace: Volterra
dependency_layer: HarmonicAnalysis
status: production
source: p10a-resolvent-perturbative
tags:
  - landau-damping
  - volterra
  - resolvent
  - nonvacuity
  - witness
---

# The P10a hypothesis set is inhabited, nondegenerately (P10a Layer 5)

## Main definitions
- `witnessPotential` -- the witness potential `W(k) = |k|^{-2}/4`, i.e. `ass:P00-potential` at `C_W = 1/4`, `gamma_W = 1`, with equality.
- `witnessGaussian` -- the witness background transform `f0hat(eta) = e^{-(norm of eta)^2/2}`.

## Main theorems
- `witnessPotential_apply`, `witnessGaussian_apply` -- the two unfolding lemmas.
- `norm_witnessPotential` -- `ass:P00-potential` for the witness potential, with **equality**.
- `measurable_witnessGaussian` -- the witness background is measurable, being continuous.
- `norm_witnessGaussian_le` -- **`ass:P10a-analytic`** for the witness background at `lambda_0 = 1`, `C_f0 = e^{1/2}`.
- `perturbative_hypotheses_nonvacuous` -- the hypothesis set of `thm:P10a-existence` is inhabited, and the kernel does not vanish identically.

## Mathematical role
`thm:P10a-existence` adds two things to the landed P10 bundle: one new standing hypothesis on the
background (`ass:P10a-analytic`) and one smallness threshold (`eq:P10a-star`).
`_formalization/run_acceleration.md` section 7 measured that a hypothesis bundle without a
**nondegenerate** inhabitation theorem closes nothing -- the all-zero datum satisfied P08's
134-field bundle twice. Here the specific degeneracy to rule out is that a vanishing background
transform makes the kernel, and hence the resolvent, identically zero, which inhabits everything
and collapses `prop:P10-volterra` to the tautology that the density equals its own source. The
final conjunct of `perturbative_hypotheses_nonvacuous` -- the kernel is nonzero at some positive
time and some nonzero mode -- is exactly what rules that out, so it is part of the statement and
not a remark.

The threshold reads `C_W C_f0 = e^{1/2}/4`, about `0.412`, against `e/4`, about `0.680`; the
Gaussian is exponentially localized at every rate because the constant `e^{lambda_0^2/2}` is free
(`GevreyScalarInequalities.exp_neg_sq_le_exp_neg_linear`).

**No `alignment:` row.** The source's `rem:P10a-witness` only observes that the hypothesis set
needs an inhabitation check; it asserts nothing, so it claims no declaration. This module is the
answer to the remark, deliberately recorded as prose (here and in the Lean docstring) rather than
as a fidelity row for a statement the source does not make.

## Downstream users
None; this is a terminal witness. It is the object a reader should instantiate to check that
`Perturbative/Kernel.lean`'s hypotheses are satisfiable.

## Compatibility notes
`0 < d` is genuinely needed and is used in exactly one place, the nondegenerate mode
`k = (1,...,1)`: at `d = 0` the punctured lattice is empty and no such mode exists. Contrast
`Resolvent/Witness.lean`'s `nonvacuity`, which needs no dimension hypothesis because its clauses
are vacuous at `d = 0`; here a conjunct asserts existence of a mode, so it is not.

**No bridge to the Gaussian tree**: nothing here *uses* `Volterra.ModelKernelBound`,
`Volterra.eps0`, `rhoNeumann` or `volterraSolution_unique` (`rem:P10a-no-bridge`), and nothing
imports `Volterra/GaussianKernel.lean`, `Volterra/GaussianMain.lean` or
`Volterra/Uniqueness.lean`, even transitively; as on `Perturbative/Kernel.lean`'s page, the
guarantee is a use-site one, `ModelKernelBound` and `eps0` being in the transitive closure through
`Resolvent/Reduction`. The Gaussian appearing in `witnessGaussian` is a Gaussian in the **velocity
frequency** of a fixed background, not the Gaussian-in-time kernel bound of `ModelKernelBound`.

## Deferred tasks
This is a **hypothesis-set** witness, not a physical equilibrium. The physical (Maxwellian) witness
remains open, `_formalization/deferrals.yaml#MATH-P07-maxwellian`; of it,
`GevreyScalarInequalities.exp_neg_sq_le_exp_neg_linear` discharges the *(P0-analytic)* half only,
and the Gevrey/moment half (`ass:P07-f0`) is untouched. The general Penrose-stable, `O(1)`-size
case is likewise not covered, `_formalization/deferrals.yaml#MATH-P10a-penrose-general`.
