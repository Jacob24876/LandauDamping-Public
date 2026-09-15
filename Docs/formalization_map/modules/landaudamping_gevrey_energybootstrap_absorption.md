---
module_path: LandauDamping/Gevrey/EnergyBootstrap/Absorption.lean
import_path: LandauDamping.Gevrey.EnergyBootstrap.Absorption
namespace: LandauDamping.EnergyBootstrap
dependency_layer: Asymptotics
status: partial
source: p09-energy-bootstrap-improvement
alignment:
  - label: prop:P09-D-holds
    declaration: absorption_of_trace
    status: proved
    divergence: the Gevrey radius, its derivative, the dissipation lower bound constant and the
      trace constant are free reals rather than the P01 objects, so the proposition is the
      four-monotonicity chain over abstract scalars; `kappa >= 4` is stated as a genuine hypothesis,
      as the source requires.
  - label: cor:P09-closing
    declaration: absorption_of_bootstrap
    status: proved
    divergence: the three instantiations of the smallness condition displayed by the source name
      the two candidate radii and P01's radius, so they belong to the P01 radius slice and are not
      here; and "P01's radius: none exists" is a non-statement, not a theorem.
  - label: prop:P09-pointwise
    declaration: forcing_bound_absorbed
    status: partial
    divergence: the two imported estimates are HYPOTHESES rather than instances of the landed
      `sum_abs_inner_background_le` (P07) and `nonlinear_commutator_estimate` (P08); discharging
      them from those two is blocked on the carrier seam (register entry
      `MATH-P09-carrier-seam`) and on the normalization flag P07 and P08 both record. The bracket
      square is carried as a free real rather than as a square, so that instantiating it at
      `jbr t ^ (2 : Real)` matches `EnergyScalars.forcing` syntactically.
tags:
  - landau-damping
  - gevrey
  - energy-bootstrap
  - absorption
  - dissipation
  - asymptotics
---

# The absorption (D) at every time, and the pointwise forcing bound

## Main definitions
None.

## Main theorems
- `absorption_of_trace` -- **`prop:P09-D-holds`**: the dissipation lower bound, the trace bound, a ceiling on the energy and one smallness give the absorption at every time of the interval.
- `absorption_of_bootstrap` -- **`cor:P09-closing`**: the same, with the ceiling supplied by the energy half of the bootstrap hypothesis and the smallness read as an upper bound on `eps_0`.
- `forcing_bound_absorbed` -- **`prop:P09-pointwise`**: the two imported pointwise estimates plus the absorption give the forcing bound the master theorem's bundle asks for.

## Mathematical role
The master theorem takes the absorption as a hypothesis, as P08's own corollary does. P09, unlike
P08, integrates from `0`, so it needs the absorption at **every** time including `t = 0`. This
module proves that the quantitative dissipation lower bound, the trace bound and one smallness
deliver exactly that.

`kappa >= 4` is a genuine hypothesis and must be stated. Under P01's parameter hierarchy it is free
-- `kappa > b + d/2 + 9 > 15` -- but **no other step of P09 uses the Sobolev exponent beyond
`sigma >= q`**, so a formalization that omits it finds the absorption unprovable. It is exactly
what converts the nonlinear term's two lost powers of the bracket into the shape the dissipation
lower bound can meet.

## Downstream users
`forcing_bound_absorbed` is what supplies the `forcing` field of
`EnergyScalars` (`Gevrey/EnergyBootstrap/Master.lean`) at the forcing function taken to be the sum
of the two pairing moduli. `absorption_of_bootstrap` is what a bootstrap consumer calls to
discharge the absorption hypothesis.

## Compatibility notes
Nothing here names `LandauDamping.lam`, so this layer is **independent of the P01 radius change**:
the dissipation lower bound enters only as the hypothesis `clam * jbr t ^ (-2 : Real) <= dotlam t`,
with a free constant, exactly as the P09 intake notes ask.

`_hK` and `_hR` are kept in the signatures so the hypothesis lists match the blueprint, and are
underscore-prefixed because the proofs do not consume them.

## Deferred tasks
Discharging the two hypotheses of `forcing_bound_absorbed` from the landed P07 and P08 estimates:
register entry `MATH-P09-carrier-seam`. The trace bound itself remains hypothesized; register
entry `MATH-P08-trace`, narrowed by this packet's source to the transfer step alone.
