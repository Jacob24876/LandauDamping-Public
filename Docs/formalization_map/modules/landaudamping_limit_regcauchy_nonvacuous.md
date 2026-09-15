---
module_path: LandauDamping/Limit/RegCauchy/Nonvacuous.lean
import_path: LandauDamping.Limit.RegCauchy.Nonvacuous
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - cauchy
  - nonvacuity
  - regularized-solution
---

# Conditional non-vacuity of the regularized Cauchy class

## Main definitions

2026-09-07 correction: the residual numerical `henerTop` field now sums only through `d / 2 + 2`, the order consumed by the field trace estimate. The constructor copies this reduced field into `RegClass`. Source implementation; validation and final construction wiring pending.

- `RegClassResidual` — the exact analytic fields of the strengthened `RegClass` not currently
  supplied by the global-data solution theorem.
- `RegCauchyConclusion` — the quantitative conclusion of `reg_cauchy_stability`.

## Main theorems

- `s3RegX_low_of_regClassResidual` — `RegClass.hS3` at any solution carrying the residual, from
  `RegClassResidual.hL2` alone.
- `s3RegX_mid_of_regClassResidual` — `RegClass.hS3mid` from `RegClassResidual.hfin`'s Gevrey
  conjunct, under `s3Admissible`.
- `regClass_of_globalData` — constructs `RegClass` from the global solution theorem's moment
  naming and forward-time smoothness clauses, the two `S3` bundles, and `RegClassResidual`.
- `reg_cauchy_nonvacuous` — constructs both classes, derives `RegDiffLicense` and the item-22
  remainder bridge, and applies item 24 under the sole remaining energy input.

## Mathematical role

Audits blueprint item 26 against the live global-data surface.  The construction discharges
`hvelTop`, `hareg`, `hmeasfib`, `hf0measFibre`, `hS3` and `hS3mid` without adding them to the
residual.  It does not pretend that retained-range estimates provide one-extra-moment numerical
bounds.

## Downstream users

The Layer D checkpoint and any later construction that supplies the residual analytic estimates.

## Compatibility notes

Neither `RegDiffLicense` nor `RegRemainderInput` is residual: both are derived from the two
`RegClass` witnesses. The only equation-level hypothesis of the stability application is
`RegEnergyInput`.

`RegClassResidual` no longer carries `hS3`/`hS3mid`: both are theorems about its own `hL2` and
`hfin` (`Limit/RegLicence/S3Fibre.lean`), so `regClass_of_globalData` takes them as slots — filled
for free at any solution by `s3RegX_low_of_regClassResidual`, and under `Limit.s3Admissible` by
`s3RegX_mid_of_regClassResidual`.  Its remaining non-horizon fields are stated on `Set.Ici 0`,
matching `RegClass`; `reg_cauchy_nonvacuous` therefore asks for `s3Admissible P q0` in place of
`q0Admissible P q0`.

`RegClassResidual` no longer carries `hint` either (2026-09-05), and this one is a **deletion, not
a discharge**: the field asked for the regularizer's heat convolution at *every* multi-index, was
redundant at `α = 0` (`Limit.RegClass.hint_zero_at`, `Limit/RegLicence/Class.lean`, from
`hfinTop` and `hmeasfib`), and a census of the whole tree found every consumer spending it at
`α = 0` and nowhere else — eight sites in `Limit/RegCauchy/{Lin,Rem,RemAssembly}.lean`, each now
reading `C.hint_zero_at C.heps t ht`. Its all-`α` binder was the last qualitative obstruction to
inhabiting the residual at the constructed witness, since outside `|α| ≤ ⌊m⌋ + 1` the construction
asserts nothing about `S.a t α`. The residual is down to fourteen fields; `regClass_of_globalData`
simply loses the line `hint := R.hint`. See `MATH-P15D-regclass-globaldata`.

## Deferred tasks

- `MATH-P15D-regclass-globaldata` — connect the global-data solution and uniform-bound theorems to
  every surviving field of `RegClassResidual`. Narrowed 2026-09-05: the time mismatch is gone (the
  residual is on `Set.Ici 0`, which is where the solution theorem's clauses hold), `hS3`/`hS3mid`
  have left the residual, and `hL2Top`/`hfinTop` were already in hand; narrowed again the same day
  when `hint` was deleted outright (see the compatibility note above). What remains is the
  numerical group — `henerTop`, `hboundMid`, `hbound`, `hf0bound`, `hf0boundOne`, `hl1L2` — and the
  identification of `global_bound_family`'s family with the existential solution witness.
- `HYG-P15D-hint-deletion-stale-prose` — two `Limit/RegLicence/` docstrings held by concurrent
  packets still describe the deleted `hint` as a live `RegClass` obligation.
- `MATH-P15D-energy-input` — discharge the squared-energy derivative input.
