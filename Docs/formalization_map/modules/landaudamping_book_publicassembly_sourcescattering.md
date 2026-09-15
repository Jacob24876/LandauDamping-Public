---
module_path: LandauDamping/Book/PublicAssembly/SourceScattering.lean
import_path: LandauDamping.Book.PublicAssembly.SourceScattering
namespace: LandauDamping.Limit.SourceConstruction
dependency_layer: Kinetic
status: production
tags:
  - finite-source
  - scattering
  - epsilon-limit
---

# Scattering inputs from source construction

## Main definitions

None.

## Main theorems

- `positiveScaleSeq_densityTrace_measurable` — density traces of the padded family are measurable along the standard positive scale sequence.
- `positiveScaleSeq_rhoIntegrand_ne_top` — the associated time-integrated density functional is finite on every nonnegative interval.
- `positiveScaleSeq_rho_eps_le_sourceBudget` — the standard scale sequence satisfies the sharp density estimate determined by the actual source budget.
- `LandauDamping.Limit.SourceConstruction.globalScatteringData` — the retained construction yields scattering data at the completion moment ranges with explicit density, energy, and source-size constants.

## Mathematical role

These lemmas package the density hypotheses needed by the global scattering-data constructor.
Inside the source window they project the retained small-data estimates; outside it they use the
retained zero extension. Thus the existing positive scale sequence works at every index.

## Downstream users

The public source-to-scattering and four-clause assembly theorems.

## Deferred tasks

None.
