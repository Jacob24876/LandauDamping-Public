---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalFieldEverywhere.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalFieldEverywhere
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
alignment:
  - label: thm:MV
    declaration: GlobalEquationFamily.fieldDamping_everywhere_of_ae
    status: partial
    divergence: >-
      This exact continuity upgrade is conditional on the already-landed almost-everywhere global
      field estimate; it does not itself construct the regularized solution family supplying that
      input or assemble the source theorem's other clauses.
tags:
  - landau-damping
  - r12
  - epsilon-limit
  - field-damping
  - everywhere
---

# `LandauDamping/Limit/EpsilonLimit/GlobalFieldEverywhere.lean`

## Main definitions

- `fieldDampingTerm` — one nonzero Fourier-mode summand of the exponentially weighted squared
  global electric-field display.

## Main theorems

- `GlobalEquationFamily.continuousOn_fieldDampingPartialSum` — every finite mode partial sum is
  continuous on `[0, ∞)`.
- `GlobalEquationFamily.fieldDamping_everywhere_of_ae` — an almost-everywhere bound on positive
  time for the full extended-nonnegative series holds at every `t ≥ 0`.

## Mathematical role

The global trace is continuous through the forward endpoint. Multiplication by the fixed field
symbol, the Gevrey weight, norm-square, `ENNReal.ofReal`, and finite summation preserve that
continuity. For a fixed finite mode set, the almost-everywhere bound therefore extends to all of
`[0, ∞)`. Taking the supremum over finite subsets via `ENNReal.tsum_eq_iSup_sum` yields the full
series bound without claiming continuity or summability of the infinite series.

## Interval and regime

Every `t ≥ 0` and every field component, under `d < 2q` and `q ≤ ⌊m⌋`. The input bound is assumed
almost everywhere on `(0, ∞)`.

## Downstream users

Packet A's public four-clause assembly applies the theorem to the global field estimate from
`GlobalFieldDamping.lean`.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- Construction of the almost-everywhere input belongs to `GlobalFieldDamping.lean`; this module
  proves only the endpoint and null-set removal step.
