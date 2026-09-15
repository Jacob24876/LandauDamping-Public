---
module_path: LandauDamping/Limit/DatumBridge/Classes.lean
import_path: LandauDamping.Limit.DatumBridge.Classes
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: initialClassAt_datumRadius_of_physical
    status: partial
    divergence: >-
      `Limit.InitialClassAt`, `Limit.MomentData` and `Limit.GevData` are built from a literal
      physical `h_in` rather than carried at an abstract coefficient family, which is what the
      trigger of `MATH-R10-datum-physical-bridge` names. The datum hypothesis is
      `Limit.PhysicalInitialDatum` and its three recorded differences from the source's displayed
      functional are inherited verbatim (the sharp Sobolev weight, the all-order moment range,
      and the per-mode reading — the last being weaker, hence free). The **equilibrium** half of
      both bundles is carried as a hypothesis: it is R3's bridge, not this packet's.
  - label: thm:MV
    declaration: momentData_of_physical
    status: partial
    divergence: >-
      The four datum fields are built from `Limit.PhysicalInitialDatum` and inherit its divergence;
      the four equilibrium fields are hypotheses.
  - label: thm:MV
    declaration: gevData_of_physical
    status: partial
    divergence: >-
      The datum field is built from `Limit.PhysicalInitialDatum` and inherits its divergence; the
      equilibrium field is a hypothesis.
tags:
  - datum-bridge
  - admissibility
  - public-assembly
---

# The datum bridge, Layer D — the three admissibility classes, from a literal `h_in`

## Main theorems

- `momentData_of_physical` — `Limit.MomentData`'s datum half, built from a literal physical
  perturbation.
- `gevData_of_physical` — `Limit.GevData`'s datum half, likewise.
- `initialClassAt_datumRadius_of_physical` — **the declaration the trigger of
  `MATH-R10-datum-physical-bridge` names**: `InitialClassAt` at the datum radius, from `h_in`.
- `physCompetitorFamily_zero_fun` — the analysis map of the zero datum is the zero field.
- `physicalInitialDatum_zero` — **non-vacuity**: the datum hypothesis is inhabited.

## Mathematical role

The datum family is `Limit.physCompetitorFamily h_in`, the same map that sends a literal Schwartz
equilibrium to the machinery's equilibrium family (`Limit.physCompetitorFamily_schwartz`), so both
summands of the source's initial trace `F(0) = f⁰ + h_in` are read in one convention. The datum
half of both bundles is *built*; the equilibrium half is *carried*, because it is R3's bridge.

## Compatibility notes

`physicalInitialDatum_zero` shows the datum hypothesis is not an empty class and no more than
that. The *nondegenerate* witness — the datum-side twin of `Limit.equilibriumClass_gaussian` — is
`Limit.exists_nondegenerate_physicalInitialDatum`
(`LandauDamping/Limit/DatumBridge/GaussianDatum.lean`), which closes
`MATH-R10-datum-physical-nondegenerate`.
