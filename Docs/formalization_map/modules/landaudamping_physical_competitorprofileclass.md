---
module_path: LandauDamping/Physical/CompetitorProfileClass.lean
import_path: LandauDamping.Physical.CompetitorProfileClass
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - uniqueness
  - physical-side
  - free-transport
  - electric-field
---

# The competitor's profile is a class member, and its field is `ℓ¹`

## Main theorems

- `PhysicalCompetitor.memPhysHkEll_physProfile` — the competitor's free-transport profile
  `Limit.physProfile f⁰ F t` lies in `H^K_L` at every horizon time.
- `PhysicalCompetitor.periodicX2pi_physProfile` — …and is `2π`-periodic in position.
- `PhysicalCompetitor.summable_norm_bareFieldCoeff` — **`hE` at the competitor**: the field
  coefficients of the competitor's own profile are `ℓ¹` in every component.

## Mathematical role

Every statement of Layer D is proved at an *arbitrary* member `g` of the physical class, periodic
in position, whose field coefficients are `ℓ¹`. This module discharges those three hypotheses at
the object the equation is actually about, so that no downstream statement has to carry them.

The class membership is two landed steps: `Limit.PhysicalCompetitor.memPhysHkEll_sub` puts the
perturbation `F(t) − f⁰` in the class (`f⁰` is Schwartz, hence in every class), and
`Limit.memPhysHkEll_shear` transports that through the free-transport shear `z ↦ z + t·v`.

The `ℓ¹` bound is `Limit.summable_norm_bareFieldCoeff_of_memPhysHkEll` at `N := d + 1`, and the
whole content is that the class floors pay for that `N`:

| side condition | at the floors |
|---|---|
| `1 ≤ N` | `1 ≤ d + 1` |
| `d < 2N` (the lattice `p`-series) | `d < 2d + 2` |
| `2N + 1 ≤ K` (the position envelope) | `2d + 3 ≤ 5d + 6 ≤ K` |
| `d < 2L` (the velocity Cauchy–Schwarz) | `d < 4d + 8 ≤ 2L` |

Stating the discharge against the floors once means that arithmetic is checked in one place
instead of at every consumer.

## Interval and regime

Every `d`, every horizon `T`, every `t ∈ [0, T]`, every shear parameter `s` and component `j`;
class orders at the floors `physClassFloorK d = 5d + 6 ≤ K`, `physClassFloorL d = 2d + 4 ≤ L`.
The kernel hypothesis is `cleanLD.tex`'s own `|Ŵ(k)| ≤ C_w|k|^{-2}`. No smallness, no Gevrey,
no `ε`.

## Downstream users

`LandauDamping/Physical/ProfileDeriv.lean` and the rest of Layer D; blueprint items 19.24, 19.26,
19.28 and 19.30 all consume `hE` through this module.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
