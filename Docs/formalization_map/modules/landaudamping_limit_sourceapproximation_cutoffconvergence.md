---
module_path: LandauDamping/Limit/SourceApproximation/CutoffConvergence.lean
import_path: LandauDamping.Limit.SourceApproximation.CutoffConvergence
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - source-approximation
  - strong-convergence
---

# Strong convergence across lattice modes

## Main theorems

- `Jeps_eq_Pieps_heatConvolution` — identifies the two convolution orientations by reflection and translation.
- `eventually_Pieps_eq_one` — each fixed lattice mode is eventually retained.
- `memLp_Jeps_fibre` — the cutoff preserves fibre L2 membership.
- `eLpNorm_Jeps_sub_le` — uniform domination of the fibre error by twice its source norm.
- `tendsto_eLpNorm_Jeps_sub_self` — strong L2 convergence in each fibre.
- `lintegral_enorm_sq_eq_eLpNorm_two_sq` — exact ENNReal square-integral identity.
- `tendsto_weightedCoeffSq_Jeps_sub_one` — dominated convergence over counting measure gives convergence of the full unweighted coefficient energy.

## Mathematical role

The spatial cutoff is eventually one on each fixed mode. The heat contraction supplies a summable
dominator for the squared errors, so passing from one fibre to all lattice modes is justified by
dominated convergence. Source coefficient measurability and actual L2 finiteness remain explicit.

## Remaining packet work

The physical coherent approximation and mass correction are separate packet D constructions.
