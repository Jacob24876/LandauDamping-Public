---
module_path: LandauDamping/Gevrey/EnergyBootstrap/Scalars.lean
import_path: LandauDamping.Gevrey.EnergyBootstrap.Scalars
namespace: LandauDamping.EnergyBootstrap
dependency_layer: Asymptotics
status: production
source: p09-energy-bootstrap-improvement
alignment:
  - label: lem:P09-QE
    declaration: sum_gevreyNormB_sq_le
    status: proved
    divergence: the LEFT half of `eq:P09-QE`, `Q <= E^2`, at the **coefficient** carrier
      (`gevreyNormB` / `weightedCoeffSq`), which is the carrier `Ener_eps` is built from. The same
      source statement at the `mixedL2` carrier is `Nonlinear.sumMixedL2Sq_le_sumMixedL2_sq`, a
      different Lean statement; neither implies the other, and bridging them is register entry
      `MATH-P09-carrier-seam`.
  - label: lem:P09-QE
    declaration: sq_sum_gevreyNormB_le
    status: proved
    divergence: the RIGHT half of `eq:P09-QE`, `E^2 <= N_m Q`, at the coefficient carrier; same
      carrier caveat as the row above. `N_m` enters only as the cardinality of the multi-index set,
      never as `binom(m+d, d)`, so `MATH-P08-Nmchoose` stays avoided.
tags:
  - landau-damping
  - gevrey
  - energy-bootstrap
  - cauchy-schwarz
  - asymptotics
---

# `lem:P09-QE` at the coefficient carrier

## Main definitions
None.

## Main theorems
- `one_le_Nm_cast` -- `1 <= (N_m : Real)`, the shape `EnergyScalars.hNm` asks for; from `Nm_pos`, i.e. from the multi-index set being nonempty.
- `sum_gevreyNormB_sq_le` -- **`lem:P09-QE`, left half**: `sum_alpha B-norm^2 <= (sum_alpha B-norm)^2`, by expanding the square (no `N_m`).
- `sq_sum_gevreyNormB_le` -- **`lem:P09-QE`, right half**: `(sum_alpha B-norm)^2 <= N_m sum_alpha B-norm^2`, Cauchy-Schwarz on the counting measure of the index set.

## Mathematical role
P01 defines `Ener_eps` with the *sum* of the alpha-wise norms while the energy identity controls
the *sum of squares*; the two differ by a factor that is genuine content, and **both directions are
used** -- the first to convert the initial datum, the second to return from the energy identity to
`Ener_eps`. Every `N_m` in P08's constants and in P09's conclusions comes from an instance of this
comparison.

Only finiteness of the index set is used. The closed form of `N_m` is never touched.

## Downstream users
`EnergyScalars_of_bootstrapQuantities` (`Gevrey/EnergyBootstrap/Instantiation.lean`) discharges the
`QE` and `EQ` fields of `EnergyScalars` from exactly these two lemmas, and `one_le_Nm_cast`
discharges `hNm`.

## Compatibility notes
The **two-carrier** situation is the hazard this module exists to make visible. P07's landed
`sum_abs_inner_background_le` bounds by the `gevreyNormB` / `weightedCoeffSq` quantities this
module works with; P08's landed `nonlinear_commutator_estimate` bounds by `Fsq`, built from
`mixedL2`. So `lem:P09-QE` is needed at *both* carriers, it is a different Lean statement at each,
and the bridge between them exists in neither repository. Register entry `MATH-P09-carrier-seam`.

## Deferred tasks
The carrier bridge itself, per `MATH-P09-carrier-seam`. Nothing else.
