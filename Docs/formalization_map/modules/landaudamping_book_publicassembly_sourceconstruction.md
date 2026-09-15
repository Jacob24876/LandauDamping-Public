---
module_path: LandauDamping/Book/PublicAssembly/SourceConstruction.lean
import_path: LandauDamping.Book.PublicAssembly.SourceConstruction
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - finite-source
  - global-construction
---

# Public source construction

## Main definitions

- `SourceConstruction` — one regularized family and coherent global limit, retaining the scale window, the all-scale padded family, horizon times, the potential constant, the proved potential and commutator orders, and the padded family's velocity, regularity, and Gevrey witnesses.

## Main theorems

- `exists_sourceConstruction_pinned` — the source constructor with equalities identifying its threshold and field witnesses from a prescribed analytic cap.
- `SourceConstruction.vlasov` — the global carrier solves the physical Vlasov equation with the prescribed kernel at every positive time.
- `SourceConstruction.classConst_le_analyticBound` — the class constant at every horizon is bounded by a named expression in the displayed analytic moment bound.
- `measurable_source_equilibrium` — measurable equilibrium moment coefficients, used privately by the constructor.
- `exists_sourceConstruction` — choose positive thresholds before the finite source datum, derive its approximation classes internally, and construct a global carrier under the source-size bound.

## Mathematical role

This is the assembly helper for the public wrapper. It takes the compiled equilibrium and parameter conditions explicitly. The public wrapper supplies those conditions from the advertised hypotheses. No datum envelope, initial-class, or class-residual assumption occurs in the constructor. The qualitative constants used to construct each smooth approximation do not enter the uniform quantitative class constant.

The threshold and field constant are chosen at the analytic upper bound for the equilibrium background norm. The common class budget uses the fixed threshold; the same regularized witnesses retain their sharper source-size-dependent energy and field estimates for subsequent limit estimates. The approximation scale is clipped at one without changing its germ at zero. The original family remains available through `family` on the positive scale window, while `paddedFamily` identifies every horizon with one padded family at all scales.

## Downstream users

SourcePublic, SourceConstructionTrace, and subsequent quantitative limit assembly.

## Deferred tasks

The independent comparator belongs to the later approved packets.
