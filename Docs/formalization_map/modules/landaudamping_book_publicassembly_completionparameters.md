---
module_path: LandauDamping/Book/PublicAssembly/CompletionParameters.lean
import_path: LandauDamping.Book.PublicAssembly.CompletionParameters
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
tags:
  - r12
  - moment-budget
---

# `LandauDamping/Book/PublicAssembly/CompletionParameters.lean`

## Main definitions

- `completionMomentOrder` — the approved final moment floor, `3 * (d / 2) + 7`.

## Main theorems

- `completionMomentOrder_pos` — positivity of the floor.
- `oldMomentBound_of_completion` — the new floor implies the older parameter compiler's real inequality `d + 4 < m`.
- `completionMomentBudget` — enough moments for `mrange = d / 2 + 2` and trace order `d / 2 + 1`.
- `completionScatteringRange` — the retained scattering range `m - 1` fits within `m`.

## Mathematical role

Packet A implements decision 14 without strengthening the internal parameter compiler.
Natural-number division is the floor in the amended source theorem.
