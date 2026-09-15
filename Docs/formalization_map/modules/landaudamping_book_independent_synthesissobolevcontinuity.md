---
module_path: LandauDamping/Book/Independent/SynthesisSobolevContinuity.lean
import_path: LandauDamping.Book.Independent.SynthesisSobolevContinuity
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - synthesis
  - sobolev
  - continuity
  - gevrey
---

# Sobolev continuity of finite Gevrey synthesis

## Main theorems

- `tendsto_eLpNorm_iteratedFDeriv_synth_apply` — coefficient Gevrey convergence transfers to the physical `L2` norm after fixed-direction derivative evaluation.
- `tendsto_eLpNorm_iteratedFDeriv_synth` — the finite physical-phase basis lifts those scalar limits to the full multilinear derivative norm.

## Mathematical role

This module transfers common positive-radius Gevrey convergence of coefficient differences into
the derivative `L2` convergence needed by the physical `H^K_L` distance.

## Deferred tasks

None.

## Main theorems

- `FiniteGevreyCoeff.sub` — Finite Gevrey coefficients are closed under subtraction.
- `synth_sub_of_finiteGevreyCoeff` — Synthesis respects subtraction of finite weighted coefficients.
- `continuousPhysicalHkEllOn_synth` — Coefficient convergence supplies physical Sobolev trajectory continuity.
