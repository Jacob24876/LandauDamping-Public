---
module_path: LandauDamping/Book/PublicAssembly/SourceDecay.lean
import_path: LandauDamping.Book.PublicAssembly.SourceDecay
namespace: LandauDamping.Limit.SourceConstruction
dependency_layer: Kinetic
status: production
tags:
  - finite-source
  - scattering
  - decay
---

# Decay from source construction

## Main definitions

- `sourceScatteringConstCap` — a numerical upper bound for the source scattering coefficient in terms of the public parameters and displayed analytic source cap.

## Main theorems

- `fieldDamping_everywhere_sourceBudget` — the regularized field estimate passes to every nonnegative time with the explicit source-size budget.
- `weightedFieldSquare_summable_sourceBudget` — the same estimate proves summability of the all-mode real square series used by the independent field norm.
- `LandauDamping.Limit.SourceConstruction.weighted_scattering_rate` — the internally constructed scattering carrier has a finite Gevrey limit profile and the quantitative weighted convergence rate.
- `sourceScatteringConstCap_nonneg` — the numerical scattering cap is nonnegative under the source radius and kernel hypotheses.
- `weighted_scattering_rate_le_analyticCap` — the same limiting profile obeys the rate with the numerical analytic-cap coefficient.

## Mathematical role

The first theorem upgrades the retained almost-everywhere regularized field estimate through the
global carrier's continuity. The second constructs scattering data internally and exposes its
finite limiting profile and source-size-linear decay estimate.

## Downstream users

The public finite-source field and scattering clauses.

## Deferred tasks

None.
