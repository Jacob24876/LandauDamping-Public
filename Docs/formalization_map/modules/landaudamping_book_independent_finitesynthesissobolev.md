---
module_path: LandauDamping/Book/Independent/FiniteSynthesisSobolev.lean
import_path: LandauDamping.Book.Independent.FiniteSynthesisSobolev
namespace: LandauDamping.IndepMV
dependency_layer: Kinetic
status: production
tags:
  - source-data
  - derivatives
  - lp
  - sobolev
---

# Finite synthesis Sobolev membership

## Main definitions

- `physicalPhaseToEuclidean` — the continuous linear change from the source physical product norm
  to the Euclidean Fourier chart.

## Main theorems

- `memLp_iteratedFDeriv_synth_apply` — every fixed-direction evaluation of every iterated
  derivative of a finite Gevrey synthesis belongs to physical `L²`.
- `memLp_iteratedFDeriv_synth` — finite-basis control upgrades the fixed evaluations to `L²` of
  the full continuous multilinear derivative.
- `physicalMoment_eq_uncurry_synth_of_isMixedSynthesis` — the literal mixed synthesis identity
  identifies a retained physical moment with its normalized synthesized coefficient.
- `memPhysicalHkEll_synth_of_momentSynthesisOn` — retained finite Gevrey moment coefficients give
  static physical `H^K_L` membership at every finite derivative order.

## Mathematical role

This module closes the static Sobolev part of the independently stated physical class. It uses
exactly the retained coefficient range and introduces no higher-moment hypothesis.

## Downstream users

The independently constructed scattering profile and the later physical time-continuity layer.

## Deferred tasks

None.

## Main theorems

- `physicalPhaseToEuclidean_apply` — Coordinate formula for the physical phase identification.
