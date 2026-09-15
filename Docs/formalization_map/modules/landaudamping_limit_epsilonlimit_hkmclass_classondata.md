---
module_path: LandauDamping/Limit/EpsilonLimit/HkmClass/ClassOnData.lean
import_path: LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOnData
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: partial
source: cleanld
tags:
  - uniqueness
  - horizon
---

# Horizon class order descent and difference data

## Main theorems

- `UnregProfileSolutionOn.measFibre` — retained fibre measurability on the closed horizon.
- `UnregClassOn.restrictHorizon` — restricts every class field to a smaller closed horizon by
  interval inclusion, retaining the same size and datum constants.
- `hL2_of_le`, `hfin_of_le`, `hbound_of_le`, `pmid_le` — descend the enlarged data weight.
- `hL2mid`, `hfinMid`, `hboundMid` — intermediate weight projections.
- `hfin1`, `hbound1`, `hf0fin1`, `hf0bound1` — one-higher weight projections.
- `hL2low`, `hfin0`, `hbound0`, `hf0fin0`, `hf0bound0` — energy weight projections.
- `hfinSigma`, `hboundSigma`, `hf0measFibre`, `dim_half_lt`, `M_nonneg` — envelope order and scalar consequences.
- `diff_isVelocityMomentFamilyOn`, `diff_S3RegX`, `diff_integrable` — difference regularity at retained indices.
- `diff_meas`, `diff_measFibre`, `diff_fin1`, `diff_fin0` — difference measurability and finiteness on the horizon.

## Mathematical role

Existing uniqueness data descent proofs now consume the horizon class, keeping all time and
moment arguments inside their proved domain. These helpers add no moment budget.

## Compatibility notes

Source implementation pending Lean validation. The pairing estimates and energy derivative
consumer port remain open under `MATH-P15a-uniqueness-assembly`; this page claims no closure.
