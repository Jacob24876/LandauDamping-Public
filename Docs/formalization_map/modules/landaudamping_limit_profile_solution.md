---
module_path: LandauDamping/Limit/Profile/Solution.lean
import_path: LandauDamping.Limit.Profile.Solution
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:reg-profile
    declaration: RegProfileSolution
    status: partial
    divergence: "Exact at every multi-index, with one recorded conditionality: `regQuadMoment` is the
      `alpha`-th velocity moment of `eq:reg-profile`'s quadratic term by
      `iteratedCoordDerivX_regQuad`, whose identification step carries the term-by-term
      differentiation license of `GATE-E` (`MATH-P10-shear-momentderiv`). At `alpha = 0` the equation
      is `eq:reg-profile` in mixed Fourier coefficients with NO conditionality at all, because
      `regQuadMoment_zero` is unconditional. Two further recorded choices: `heqn` is `HasDerivAt`
      **pointwise** in `(k, eta)` rather than a.e., mirroring the landed solution concept on the
      other carrier and `ScatteringData.hdtTrace` on this one; and the bundle carries the equation
      and standing regularity only -- no energy bound, no finiteness, no field bound.
      **TRUNCATED 2026-08-22 (GATE P20-B branch (B-γ), human re-approved).** `hvel` and `heqn` now quantify over the FINITE `MultiIndex.multiIndexLeDeg d floor(P.m)` rather than over all multi-indices, so the bundle asserts the equation at `|alpha| <= floor(m)` only. A deliberate edit to a landed, audited structure: the P20 discriminator (`Limit/Existence/Interchange.lean`) measured that reaching `heqn` at `alpha != 0` needs a per-order `eta`-regularity hierarchy on ANY route, because `eq:reg-profile` is transport-type in the velocity frequency and has no `eta`-smoothing to gain it from, so the only real choice was unbounded-`alpha` versus truncated-finite-`alpha`; P16c's gate `G-2` had already measured that every actual consumer uses only `alpha` in this range, and `Limit.xlowNorm` and every landed estimate feeding the equation already sum over exactly this `Finset`. `hf0vel` is NOT truncated -- `f^0` is fixed data and the landed `Limit.iteratedCoordDerivX_gradV` consumes the full predicate. Register entry `DEC-P20-moment-construction`."
  - label: def:P15-eqn
    declaration: RegProfileSolution
    status: partial
    divergence: "Same conditionality and the same two recorded choices as the `eq:reg-profile` row:
      the quadratic term's reading as a velocity moment carries `GATE-E`'s license at `alpha != 0`
      and nothing at `alpha = 0`, and the derivative is pointwise in the frequency.
      **TRUNCATED 2026-08-22 (GATE P20-B branch (B-γ), human re-approved).** `hvel` and `heqn` now quantify over the FINITE `MultiIndex.multiIndexLeDeg d floor(P.m)` rather than over all multi-indices, so the bundle asserts the equation at `|alpha| <= floor(m)` only. A deliberate edit to a landed, audited structure: the P20 discriminator (`Limit/Existence/Interchange.lean`) measured that reaching `heqn` at `alpha != 0` needs a per-order `eta`-regularity hierarchy on ANY route, because `eq:reg-profile` is transport-type in the velocity frequency and has no `eta`-smoothing to gain it from, so the only real choice was unbounded-`alpha` versus truncated-finite-`alpha`; P16c's gate `G-2` had already measured that every actual consumer uses only `alpha` in this range, and `Limit.xlowNorm` and every landed estimate feeding the equation already sum over exactly this `Finset`. `hf0vel` is NOT truncated -- `f^0` is fixed data and the landed `Limit.iteratedCoordDerivX_gradV` consumes the full predicate. Register entry `DEC-P20-moment-construction`."
  - label: eq:P10-eqn
    declaration: RegProfileSolution
    status: partial
    source: p10-density-volterra-reduction
    divergence: "`eq:P10-eqn` is `eq:reg-profile` restated in the P10 packet; the same
      conditionality applies -- `GATE-E`'s license at `alpha != 0`, nothing at `alpha = 0` -- and
      the derivative is pointwise in `(k, eta)`.
      **TRUNCATED 2026-08-22 (GATE P20-B branch (B-γ), human re-approved).** `hvel` and `heqn` now quantify over the FINITE `MultiIndex.multiIndexLeDeg d floor(P.m)` rather than over all multi-indices, so the bundle asserts the equation at `|alpha| <= floor(m)` only. A deliberate edit to a landed, audited structure: the P20 discriminator (`Limit/Existence/Interchange.lean`) measured that reaching `heqn` at `alpha != 0` needs a per-order `eta`-regularity hierarchy on ANY route, because `eq:reg-profile` is transport-type in the velocity frequency and has no `eta`-smoothing to gain it from, so the only real choice was unbounded-`alpha` versus truncated-finite-`alpha`; P16c's gate `G-2` had already measured that every actual consumer uses only `alpha` in this range, and `Limit.xlowNorm` and every landed estimate feeding the equation already sum over exactly this `Finset`. `hf0vel` is NOT truncated -- `f^0` is fixed data and the landed `Limit.iteratedCoordDerivX_gradV` consumes the full predicate. Register entry `DEC-P20-moment-construction`."
tags:
  - landau-damping
  - p10
  - p15
  - profile-equation
  - hypothesis-bundle
---

# `LandauDamping/Limit/Profile/Solution.lean`

P10 items 7 and 8: the solution concept of `eq:reg-profile` on the coefficient carrier, and its two
witnesses.

## Main definitions

- `RegProfileSolution` — a **seven-field** bundle: the velocity-moment family `a`, the equilibrium
  family `f0`, `f0`'s naming and zero-mode-support facts, `a`'s naming fact, measurability, and
  `heqn` — `eq:reg-profile`, pointwise in `(k, eta)`, for `0 <= t`, at every multi-index of the
  **truncated** range `|alpha| <= floor(m)` (see the `alignment:` rows and the module docstring).
- `IsVelocityMomentFamilyOn` — `ass:P07-f0`'s naming predicate restricted to a `Finset` of
  multi-indices. Carries no regularity hypothesis: `CoordSobolev.iteratedCoordDerivX` is total, so
  the equation is meaningful (and, at `Limit.momentOf`, true) wherever the operator takes its junk
  value.

## Main theorems

- `isVelocityMomentFamilyOn_of_full` — the untruncated predicate implies every truncation. This is
  how every landed producer of `FieldTrace.IsVelocityMomentFamily`
  (`Limit.EquilibriumClass.hf0vel`, `Limit.InitialClass.hvelin`,
  `Limit.isVelocityMomentFamily_momentOf`) still serves the truncated field.
- `zero_mem_multiIndexLeDeg` — the zero multi-index is in every degree range, so the `alpha = 0`
  equation is always in scope. Used by every `alpha = 0` consumer of `heqn`.
- `shearDot_zero_field`, `sepsMoment_eq_zero` — two vanishing helpers for the witnesses.
- `fieldCoeff_eq_zero_of_homogeneous` — a spatially homogeneous profile generates no field: at
  `k != 0` the hypothesis kills `densityTrace`'s integrand, at `k = 0` it is `fieldCoeff`'s own `k_j`
  prefactor that vanishes.
- `regProfileSolution_of_zeroMode` — **`GATE-D(b)`**: for **any** velocity-moment family supported
  on the zero mode, the family constant in time solves the equation. Parametrized by an arbitrary
  such family, so it costs no construction.
- `regProfileSolution_zero` — the zero datum inhabits the bundle. Necessary, insufficient by itself.

## Mathematical role

`MATH-P10-regprofile` records that `eq:reg-profile` had **no** concrete Lean realization in this
repository: `NLeps` is the equation, but only over the `ImportedRegularizedEstimates` bundle, which
has zero inhabitants anywhere in either repo (`Book/MainResults.lean` says so outright). This is that
realization.

Under `GATE-A(c)` the quadratic term is not a binder — `regQuadMoment` is an explicit
`Finset.Iic`-double sum — so the equation is written at every multi-index. That is the deliverable
`prop:P15-cauchy`'s `X_low` Grönwall was waiting on: it is handed a formula rather than a naming
hypothesis. The refused `GATE-A(a)` branch would have carried `quad`, `hquadvel` and `hquad0` as
three further fields; the field count is 7 instead of 10 and **no** field is a binder for an object
the structure cannot name.

## Downstream users

`Profile/Algebra.lean` (`diff_hasDerivAt`), `Profile/Mild.lean` (items 15–16),
`Profile/Volterra.lean` (`V3`). Once P15a Layer H is written, `prop:P15a-cauchy-repaired` and
`thm:P15a-uniqueness` are its intended consumers — the blueprint's `GATE-C` deliberately withheld
them pending this module.

## Compatibility notes

- **`HasDerivAt` pointwise in `(k, eta)`, not a.e.** The reason is `Nonlinear.IsDtCoeff`'s: the
  shifted arguments `eta - t.l` are null sets for the `Lp`-based `srcCoeff`, so an a.e. formulation
  does not compose with the shear. Same choice, for the same reason, as the landed
  `RegularizedVP/ProfileGWP/Surfaces.lean` solution concept and `ScatteringData.hdtTrace`.
- **The bundle deliberately carries nothing but the equation and standing regularity.** No energy
  bound, no `X_low` finiteness, no field bound, no summability. Those belong to the consumers
  (`GlobalData13`, `ScatteringData`); duplicating them here is how
  `MATH-P14-improvement-plumbing` happened. `hmeas` is the one exception, carried because every
  downstream `weightedCoeffSq` lemma needs it and adding it later would mean editing a landed
  structure.
- `P : LDParameters d` is an index for uniformity with `ScatteringData` and `GlobalData13`; no field
  mentions it, because `eq:reg-profile` involves no parameter of `ass:P01-params`.
- **The nondegeneracy witness is the point of `GATE-D(b)`.** `run_acceleration.md` §7: "A witness
  without a nondegeneracy conclusion closes nothing. The all-zero datum satisfied the full 134-field
  bundle — measured, twice." `regProfileSolution_of_zeroMode` denies exactly the suspected
  degeneracy, that `heqn` forces `a = 0`; physically it says a spatially homogeneous perturbation
  does not evolve. The same family is the inhabitation check for `GATE-E`'s license
  (`regQuadComm_of_field_eq_zero`).

## Deferred tasks

- **The provenance half is refused, on the record.** That the coefficients of P00's `X_*`-carrier
  solution satisfy this predicate is register entry `MATH-P10-regprofile-provenance`: it needs
  `physRep` constructed (`DEC-7`, a bundle field with zero witnesses anywhere in either repo), the
  two `MeasureSpace UnitAddCircle` instance paths unified (`MATH-torus-instance`), and the `m(D)`
  isometry formalized, because `Xast d M` holds `m(D) f_eps` and not `f_eps`. Note that
  `Gevrey/CarrierDomination.lean`'s `rfl` at line 90 is a **documented trap** and is not this bridge.
- `GATE-E`'s license, inherited through `regQuadMoment`'s reading at `alpha != 0`:
  `MATH-P10-shear-momentderiv`. See
  `Docs/formalization_map/modules/landaudamping_limit_profile_quadmoment.md`.
