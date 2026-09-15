---
module_path: LandauDamping/Book/PublicAssembly/SourceBudgets.lean
import_path: LandauDamping.Book.PublicAssembly.SourceBudgets
namespace: LandauDamping.Limit.SourceConstruction
dependency_layer: Kinetic
status: production
tags:
  - finite-source
  - quantitative-bounds
  - epsilon-limit
---

# Quantitative source budgets

## Main definitions

None.

## Main theorems

- `smallDataAt_sourceBudget` — the explicit source-size budget supplies the sharp small-data input at every positive approximation scale.
- `rho_eps_le_sourceBudget` — density budget for an original solution in the retained positive scale window.
- `ener_eps_le_sourceBudget` — energy budget for an original solution in the retained positive scale window.
- `padded_enerFun_le_classConst` — the all-scale padded family retains the fixed class energy bound at every nonnegative time.
- `eventually_padded_enerFun_le_sourceBudget` — near zero, the padded family obeys the sharper pointwise energy bound determined by the actual source size.

## Mathematical role

These projections separate the fixed class threshold from the sharper budget attached to the
actual source size. Every constant is an existing explicit expression, and no datum-dependent
existential constant is introduced.

## Downstream users

The global scattering-data construction and its density and energy estimates.

## Deferred tasks

None.
