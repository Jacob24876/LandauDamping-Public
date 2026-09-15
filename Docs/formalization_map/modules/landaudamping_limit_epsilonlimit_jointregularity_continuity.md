---
module_path: LandauDamping/Limit/EpsilonLimit/JointRegularity/Continuity.lean
import_path: LandauDamping.Limit.EpsilonLimit.JointRegularity.Continuity
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - epsilon-limit
  - fourier-inversion
  - regularity
---

# The reconstruction is jointly continuous in `(t, x, v)`

## Main theorems

- `summable_latticeTermBound_of_pos` — summability of the lattice majorant from the two positivity facts alone, so that a joint statement quantified over a possibly empty parameter set need not produce a member of the decay class to get it.
- `continuousOn_latticeProfile_prod` — **the `k`-series converges uniformly in the time and the position simultaneously**, and its sum is jointly continuous: `tendstoUniformlyOn_tsum` at the `t`-, `z`- and `η`-free majorant `latticeTermBound`, then `TendstoUniformlyOn.continuousOn`.
- `continuousOn_profileReconstruction_prod` — **the double inversion is jointly continuous in `(t, z, v)`**: `MeasureTheory.continuousOn_of_dominated` against the `(t,z,v)`-free majorant `latticeProfileConst · e^{-(λ/2)⟨η⟩^s}`.
- `continuousOn_reconstruction_prod` — the same at `F`, for a time-indexed coefficient family.

## Mathematical role

Stage 2b of `_formalization/r8_classical_reconstruction.blueprint.md`, and the transport the
deferral `MATH-R8-reconstruction-time-continuity` said was missing.

The register entry's objection was about constants, not about the argument: at each time separately
the Gevrey pair moves with `t`, so a family of Stage-1 decay instances supplies no single majorant
for either interchange. `JointRegularity/Uniform.lean` supplies one, and with it in hand the two
steps are the standard ones — uniform convergence of a series with a parameter-free majorant, then
dominated convergence with a parameter-free majorant.

Doing it jointly rather than one variable at a time costs nothing, and joint continuity is strictly
stronger than the three separate continuity statements together: separate continuity in each of
three variables does not imply joint continuity, and the blueprint's Checkpoint 1 explicitly
forbids assuming that it does.

Note that neither step needs the *joint* continuity of `(t, η) ↦ â₀(t,k,η)` that
`Limit/EpsilonLimit/PointwiseEquation.lean` records as unavailable: the velocity-frequency slot
enters here only through the majorant.

## Downstream users

`JointRegularity/SpaceDeriv.lean` (the same pattern at the differentiated series) and
`JointRegularity.lean`, where the hypotheses are discharged at the landed `ε`-limit.

## Compatibility notes

**`C⁰`, not `C¹`.** Blueprint Checkpoint 2 asks for joint `C¹_{t,x,v}`; nothing here differentiates
anything. That checkpoint is met in `JointRegularity/TimeDeriv.lean` and
`JointRegularity/TimeContinuity.lean`, on the *open* horizon `(0,T)`; the `C⁰` statements here hold
on the closed `[0,T]`.

**The general statements take `S` an arbitrary set of times**, with the Gevrey pair and the
coefficient-level `ContinuousOn` as hypotheses. That is deliberate: the interesting instance is the
horizon, but the statement has nothing to do with it, and quantifying over `S` is what makes the
"one pair for every `t ∈ S`" requirement visible in the signature.

**`continuous_velocityMode_pos` was added to `ClassicalReconstruction/Synthesis.lean`** for this
module — the companion of the landed `continuous_velocityMode_freq`, in the velocity slot.

## Deferred tasks

None. `MATH-R8-reconstruction-time-continuity` is closed by this module together with
`JointRegularity.lean`'s instantiation.
