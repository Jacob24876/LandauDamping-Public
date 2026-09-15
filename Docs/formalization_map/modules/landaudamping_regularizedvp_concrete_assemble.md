---
module_path: LandauDamping/RegularizedVP/Concrete/Assemble.lean
import_path: LandauDamping.RegularizedVP.Concrete.Assemble
namespace: RegularizedVP
dependency_layer: Kinetic
status: production
source: p00b-xast-continuation
alignment:
  - label: ass:P00B-imported-estimates
    declaration: linearizedBundle
    status: partial
    divergence: >
      A **term** of the assumption bundle, so the assumption is proved inhabited — but
      at `Seps := 0`, so the vector field it carries is the **linear part**
      `−𝓕_ε[f](t)·∇_v f⁰` of `eq:reg-profile` and the quadratic term
      `S_ε(𝓕_ε[f]·𝒟ₜS_ε f)` is absent. Every field of the assumption is nevertheless
      discharged, and none is discharged trivially in the `scatteringData_zero` sense:
      A1/A2 are the real field bounds, A4 the real tame product with `C^P = d`, and
      `physRep` the carrier inclusion `A₀` of `Concrete/Recovery.lean`. A3 *is* trivial
      here, both of its summands being `0`. The budget is `m = 0` (decision `D1`), where
      the source allows any `m ≥ 0`. A further narrowing, added when gate `G3` was
      reverted to branch (P-A) on 2026-08-21: `physRep` is **not** the source's inverse
      Gevrey multiplier `m(D)⁻¹`, so `r` and `s` are carried by the bundle and unused
      (`DEC-7`, reopened).
  - label: prop:P00-continuation
    declaration: regularizedVP_linearized_gwp
    source: p00-reg-vp-gwp
    status: partial
    divergence: >
      `eq:P00-continuation`'s bound and the conclusion that the maximal time is not
      exceeded, realized at the finite horizon `T` and for the **linearized** equation
      (see the `ass:P00B-imported-estimates` row). Two further shape differences, both
      inherited from `regularizedVP_gwp_headline` rather than introduced here: the
      bound is stated pointwise on `Set.Ico 0 T` where the source writes
      `sup` over `0 ≤ t ≤ T`, and the exponent carries the physical norm of the datum
      recovered through the carrier inclusion `A₀` where the source writes the plain
      `L²` norm -- which at general `M` is the `r_* = 0` normalization rather than the
      source's `m(D)⁻¹` recovery (`DEC-7`). Unlike the headline it instantiates, this statement is
      **unconditional**: no bundle hypothesis and no `hL2ceil` hypothesis remain.
  - label: eq:P00B-global-bound
    declaration: regularizedVP_linearized_gwp
    status: partial
    divergence: >
      `prop:P00B-global`'s finite-interval `X_*` bound plus global existence, for the
      linearized equation; same three shape differences as the `prop:P00-continuation`
      row (linearized field, `Ico` rather than a supremum, recovered physical norm in
      the exponent).
tags:
  - regularized-vp
  - imported-estimates
  - bundle-instance
  - gwp-headline
  - unconditional
  - landau-damping
---

# The linearized instance, and the headline it makes unconditional

Layer F of `P16a` (blueprint items 25–27). The packet's deliverable.

## Main definitions

- `linearizedOperators` — the operator record: `Seps := 0`, `Dt := 0`, `inclMm := id` at budget
  `m = 0`, with the honest field functional and the honest tame product. Split out from the
  estimate bundle so that the `L₂` collapse and the joint-continuity proof can be stated *about*
  it — inside a single structure instance there is no name for the record under construction.
- `linearizedCF` — the bundle's field constant, the larger of A1's and A2's (which come out of
  `Concrete/Field.lean` with independent constants, while the bundle carries one `CF`).
- `linearizedBundle` — **a term of `ass:P00B-imported-estimates`.**

## Main theorems

- `linearizedOperators_L2_eq_zero` — the transport term vanishes. This is what brings the `L²`
  ceiling, and hence the headline, within reach without the skew cancellation.
- `linearizedOperators_NLeps` — the vector field is `−𝓕_ε[f](t)·∇_v f⁰`, the linear part of
  `eq:reg-profile`.
- `linearizedOperators_NL_jointContinuous` — B3′ for this instance, from
  `Concrete/Continuity.lean`.
- `linearizedCF_nonneg`, `linearizedCF_field_bound`, `linearizedCF_field_diff_bound` — A1 and A2
  at the common constant.
- `linearizedBundle_Feps_apply`, `linearizedBundle_physRep_apply`, `linearizedBundle_NL_apply` —
  three `rfl` lemmas pinning the bundle's data to the honest objects. See *Non-degeneracy*.
- `linearizedBundle_L2_eq_zero` — the vanishing transport term in the shape
  `Concrete/Ceiling.lean` consumes.
- `linearizedBundle_NL_ne_zero_of_prod_ne` — the reduction of non-degeneracy to non-vanishing of
  the concrete product.
- `regularizedVP_linearized_gwp` — **the headline, unconditional**: for `T > 0` and any datum
  there is a unique maximal solution reaching the horizon, obeying the verbatim
  `eq:P00-continuation` bound, with **no bundle hypothesis and no `hL2ceil` hypothesis**.

## Mathematical role

Everything from `RegularizedVP/Field.lean` onward was bundle-conditional, deliberately and
visibly, for the whole of Stage 7. This module removes that conditionality for the linearized
equation, by constructing the bundle rather than assuming it. `regularizedVP_localSolution`,
`regularizedVP_globalOfAprioriBound`, `mr2_maximalSolution` and `regularizedVP_gwp_headline` all
hold at `linearizedBundle` with no hypothesis beyond the potential data.

## Why `Seps := 0` still leaves the field honest

The degenerate reading of this instantiation would be `Feps := 0` as well, which is the
`scatteringData_zero` failure mode: every field discharged and nothing said. That is not what
happens. `Feps` is `FepsTotal`, the genuine field functional of `eq:P00-field-functional` built
from `pullbackField` over the physical representative; `physRep` is the carrier inclusion `A₀` of
`Concrete/Recovery.lean` -- not the source's `m(D)⁻¹`, see `DEC-7`; `CP` is `d`; and `CF` comes
from
`pullbackField_WNinf_bound`. The three `_apply` lemmas above make each of those a theorem rather
than a reading of the source.

## Non-degeneracy: established, in a later slice

Blueprint item 26 asked for a datum at which the field and the vector field are nonzero. What
this module proves is the *reduction* — `linearizedBundle_NL_ne_zero_of_prod_ne` — plus the three
`_apply` lemmas, which together place the question entirely in `pullbackField` and out of this
file. The witness itself was deferred as `MATH-P16-nondegeneracy` under blueprint risk `R4`,
which explicitly authorized registering it rather than weakening item 25; items 25 and 27 landed
unweakened.

**That entry is now closed.** `Concrete/SingleMode.lean` builds the witness by the route the entry
priced — `M = 0`, where `P_0 ≡ 1` so the carrier **is** `CylinderL2 d d`; `Fcyl.symm` realizing a
coefficient family supported at one mode `k₀ ≠ 0` inside `Pieps ε`'s support; a nonvanishing
`densityTrace` from the strictly positive `thetaepsHeat_pos` against a nonnegative bump; and
`field_eq_finsum` reading the field as a **one-term** sum, nonzero at every point with no
Fourier-uniqueness argument — and `Concrete/Nondegeneracy.lean` reads it at this bundle:
`linearizedBundle_nondegenerate` is item 26, and `exists_linearizedBundle_nondegenerate`
discharges its hypotheses at a concrete interaction symbol. Non-vanishing of the product in `L²`,
the piece the entry left open, is `prodLowTerm_singleMode_ne_zero` over
`prodLowConcrete_single`.

The witness sits at `M = 0`, whereas `def:P00-Xast` wants `M ≫ d`. `M` is irrelevant to
non-degeneracy itself, but the witness is then in a degenerate regime for the embedding clauses —
`M = 0` is **not** the intended regime generally; see `Concrete/SingleMode.lean`'s page.

## Compatibility notes

- The `v`-decay class is instantiated at the **honest** `VDecayFlux` proposition and never at
  `True` (decision `D5`), taken at the zero lift — which is the lift `Seps := 0` produces.
- Every concrete definition is written at the spelling `M + 0` (decisions `D1`/`R5`), so no
  transport between `Xast d (M + 0)` and `Xast d M` is ever performed.
- `hs : s ∈ Set.Ioc 0 1` is carried into the bundle but is **unused** by the construction: the
  recovery needs only `0 ≤ r`. It is kept because the bundle field records the admissible Gevrey
  range, and keeping it makes the bundle strictly harder to instantiate.

## Downstream users

`Concrete/Nondegeneracy.lean` — the non-degeneracy witness for this bundle. Otherwise the
intended consumers are the `P16b` upgrade to the quadratic equation and any statement that wants
an unconditional regularized-VP solution curve — see `MATH-P10-regprofile-provenance`, whose
`X_*`-carrier half this supplies.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `MATH-P16-nondegeneracy` — **closed** by `Concrete/SingleMode.lean` +
  `Concrete/Nondegeneracy.lean` (above).
- The quadratic equation is `P16b`: `MATH-P16-smoothing-xast` (A3 on the carrier),
  `MATH-P16-seps-smooth-lift`, and `DEC-8` (the `L²` ceiling with a nonvanishing transport term).
