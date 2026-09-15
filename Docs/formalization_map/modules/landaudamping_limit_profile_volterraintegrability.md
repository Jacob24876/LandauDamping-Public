---
module_path: LandauDamping/Limit/Profile/VolterraIntegrability.lean
import_path: LandauDamping.Limit.Profile.VolterraIntegrability
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
tags:
  - landau-damping
  - p22
  - volterra
  - integrability
  - analytic-licence
---

# `LandauDamping/Limit/Profile/VolterraIntegrability.lean`

P22 **Layer E item E3**: `Limit.volterra_hprofile_of_solution`'s eight analytic licences,
discharged.

## Main theorems

- `volterra_integrability_of_solution` — the eight named hypotheses of
  `Limit.volterra_hprofile_of_solution` (`hint`, `hi1`, `hi2`, `hFubini`, `hbgxi`, `hnlxi`,
  `hbgt`, `hnlt`), in the landed theorem's own order, at a `Limit.RegProfileSolution` carrying the
  pointwise barrier envelope at `q0 > d`.
- `volterra_hprofile_of_solution_of_envBound` — `eq:P10-D-step2` in the shape
  `Density.volterra_flat`'s `hprofile` field consumes, with **no** analytic licence: the eight are
  supplied, leaving only `hf0hat`, which an `Limit.EquilibriumClass` carries.

## Mathematical role

`Limit.volterra_hprofile_of_solution` proves the profile identity **from** eight integrability
hypotheses. This module pays them, from the three things the constructed solution actually carries:
the pointwise envelope at `q0 > d` with a locally bounded (in time) budget, the equilibrium's
envelope one order higher plus continuity of its velocity fibre, and joint `(s, eta)` continuity of
the solution's fibres.

Each clause is one of two engines (`Limit.integrable_thetaepsHeat_shift_mul`,
`Limit.integrable_prod_thetaepsHeat_mul`) applied to one of two bounds
(`Limit.norm_regBg_le_envBound`, `Limit.norm_regQuad_le_envBound`). The two time clauses and `hi2`
are the Fubini clause's own partial integrals. Both engines take `Measurable` integrands since
`DEC-P23-gaussian-engines-measurable`; the six call sites here supply `.measurable` on the
continuity they already had, and nothing else about this module changed.

## Downstream users

P22 Layer E item E5 (`Limit.hvolt_of_solution`) through
`Limit.volterra_flat_of_solution`, and thence `GlobalData13`'s `hvolt` field.

## Compatibility notes

- **Deviation from the blueprint's dependency list, disclosed.** P22's blueprint lists E3's deps as
  `[A3, C1, Gaussian integrability, finite_support_Pieps, Integrable.prod_mul]` and does **not**
  list E6. That list is short by one: `hbgt`/`hnlt`/`hFubini`/`hint` are statements about *time*
  regularity of an integrand in which `s` moves the Gaussian's centre, the sheared lattice argument
  **and** the field, and no amount of fibrewise data supplies it. Rather than assert it, this module
  takes it as the named hypothesis `hcont`, in exactly item E6's shape
  (`Limit.continuous_solution_in_time`), so that E6 discharges it verbatim when it lands. Register
  entry `DEC-P22-volterra-integrability-needs-E6`, which also records the two smaller blueprint
  defects: the Mathlib name is `Integrable.mul_prod`, not `Integrable.prod_mul`, and the
  equilibrium fibre needs continuity (`hf0cont`), which `RegProfileSolution` does not carry but
  `Limit.MomentData.hf0sm` supplies.
- The two fibre clauses `hbgxi`/`hnlxi` are proved at **every** real time, as the landed signature
  asks; only the four window clauses see `[0, t]`. That is why the envelope hypothesis is
  `forall s : R` with a time-varying budget rather than a window-only constant.
- **Every specialization of a joint continuity statement in the proof is a two-step `have`** (build
  the composite, then `exact` it). Writing `hcbg.comp (…)` against the fibre's expected type makes
  the elaborator solve the flexible-flexible `?g (?f xi) =?= regBg …`, which it attacks by unfolding
  `regBg` through `shearDot`'s `tsum`; measured at P22 E3, that alone exhausts a 10x heartbeat
  budget. No `set_option maxHeartbeats` is used anywhere in the item.
- No `alignment:` row: the blueprint gives item E3 `label: —`. Its content is the analytic licence
  of a landed labelled statement, whose own rows live on
  `Docs/formalization_map/modules/landaudamping_limit_profile_volterra.md`.

## Deferred tasks

- `hcont` and `hf0cont` remain hypotheses of `volterra_integrability_of_solution`
  (`DEC-P22-volterra-integrability-needs-E6`), but **the analytic half of that deferral closed on
  2026-08-30**: P23 item H1 `Limit.continuous_solution_in_time`
  (`LandauDamping/Limit/GlobalData/TimeReg.lean`) proves `hcont` in exactly this shape, and
  `Limit.MomentData.hf0sm` through `Limit.continuous_of_contDiff_chart` gives `hf0cont`. What is
  still owed is the **composition** — no declaration yet applies this theorem at those two
  arguments — which is P23 blueprint item I2. One thing the entry did not anticipate and a caller
  must know: H1 itself needs the order-`0` equation at **every real `t`**, because
  `Limit.RegProfileSolution.heqn` is one-sided and the bundle therefore does not determine the
  moment family at `t < 0` at all; that hypothesis is the eleventh conclusion of
  `Limit.exists_regProfileSolution_globalData13_unconditional`
  (`DEC-P23-regprofilesolution-heqn-one-sided`).
