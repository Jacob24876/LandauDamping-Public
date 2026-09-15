---
module_path: LandauDamping/Limit/CauchyRepair/Coulomb.lean
import_path: LandauDamping.Limit.CauchyRepair.Coulomb
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
tags:
  - landau-damping
  - p15a
  - uniqueness
  - inhabitation
  - coulomb
---

# `thm:P15a-uniqueness` at the three-dimensional Coulomb exponent

The instantiation certificate of the P19 Layer B repair. No source label: this is inhabitation, and
the labelled theorem it certifies is `thm:P15a-uniqueness`, on
`landaudamping_limit_cauchyrepair_uniqueness.md`.

## Main theorems

- `pmidOf_four_three` — `p_mid = 8` at the parameters below.
- `unreg_uniqueness_no_gamma_threshold` — the **negative** claim under the name a later reader will
  grep for: no threshold on `gamma_W` beyond `1 <= gamma_W` survives in `Limit.UnregClass`. It is
  `Limit.hside_pmidOf` re-exported, with the absence stated in its docstring in the
  `claims_absent:`-gateable form.
- `witnessPotential_conj` — `W-hat(-k) = conj(W-hat(k))` for `Volterra.Resolvent.witnessPotential`:
  it is a nonnegative real multiple of `|k|^{-2}` and `|.|` is even. This is `GATE-B(beta)`'s
  `hWconj`, which `ass:P00-potential` alone does not supply (register entry `MATH-P08-Wreal`).
- `unreg_uniqueness_coulomb` — **an actual instantiation** of
  `Limit.unreg_uniqueness_nonvacuous` at `d = 3`, `q_0 = 4`, `N = 5`, `gamma_W = 1`, `C_W = 1/4`,
  `W-hat = Volterra.Resolvent.witnessPotential 3`, with the datum threaded from hypotheses.

## Mathematical role

`Limit.UnregClass` used to carry, as a field, `bareFieldCoeff_mode_sum_le`'s finiteness side
condition read at the commutator group's data order `P_w := q_0`. With the class's own
`hN : (N : R) = q_0 + 1` that condition is exactly `gamma_W > d/2 + 1`, so at `d = 3`, `gamma_W = 1`
— the Coulomb exponent — it reads `1 > 2.5` and **the class was uninhabitable**:
`thm:P15a-uniqueness` was vacuous at the physically central case, and had been for a packet,
precisely because nothing in the repository instantiated it there.

The repair reads the same condition at the landed intermediate order
`P_w := Limit.pmidOf q0 d = q_0 + d + 1` (`eq:P15-pmid`), where it is `d/2 < d + gamma_W` — true in
every dimension for every `gamma_W >= 1`, with no hypothesis — and therefore the theorem
`Limit.hside_pmidOf` rather than a field.

`unreg_uniqueness_coulomb` is the only check of that repair that cannot rot. Here `p_mid = 8`, so
the deleted `hside` would have read `1.5 < 8 + 1 - 5 = 4` where at `P_w := q_0 = 4` it read
`1.5 < 4 + 1 - 5 = 0`. Register entry `MATH-P15a-uniqueness-coulomb`.

## Interval and regime

`d = 3` exactly; `q_0 = 4` (the canonical admissible choice `q_0 := d + 1`); `N = 5`; `gamma_W = 1`;
`C_W = 1/4`; every horizon `T >= 0` and every size `M`; no `eps` anywhere.

## Compatibility notes

⚠ **Disclosure, so this is not over-read.** `Volterra.Resolvent.witnessPotential` is a witness for
the **hypothesis set** `ass:P00-potential` at `C_W = 1/4`, `gamma_W = 1` *with equality*; it is not
the physical Coulomb/Poisson potential at this repository's normalization
(`Volterra/Resolvent/Perturbative/Witness.lean`'s own module docstring says so, and register entry
`MATH-P07-maxwellian` is open). What this file establishes is that the class's exponent conditions no
longer exclude `gamma_W = 1` at `d = 3` — exactly and only what the vacuity finding was about.

The datum `b`/`f0` is threaded from hypotheses rather than taken to be zero, as in
`Limit.unreg_uniqueness_nonvacuous`, so this is not the all-zero degeneracy either.

## Downstream users

None — it exists to be the certificate. `Meta/AxiomsAudit.lean` prints its axioms.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The physical Coulomb/Maxwellian identification is `MATH-P07-maxwellian` and is untouched here.
- `MATH-P15a-uniqueness-assembly`'s three residuals (the pair-level licences, the `henergy`
  majorant, the stationary witness) are untouched by this file; residual (c) is in fact harder after
  the repair, since a non-stationary witness now owes `X_mid` control
  (`DEBT-P19-mid-order-class`).
