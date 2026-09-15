---
module_path: LandauDamping/Limit/Profile/Unreg.lean
import_path: LandauDamping.Limit.Profile.Unreg
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:unreg-profile
    declaration: unregQuad
    status: proved
  - label: eq:unreg-profile
    declaration: unregQuad_zero
    status: proved
  - label: eq:unreg-profile
    declaration: isVelocityMomentFamily_unregQuad
    status: partial
    divergence: "Conditional on the term-by-term differentiation license `hcomm` of the shear
      product's lattice sum -- blueprint finding F5, resolved as `GATE-E(gamma)`, register entry
      `MATH-P10-shear-momentderiv`. This is the declaration that makes `unregQuad W t a alpha` the
      `alpha`-th velocity moment of the `alpha = 0` term rather than merely a definition; the
      translation half of the argument is proved, not assumed."
  - label: eq:unreg-profile
    declaration: UnregProfileSolution
    status: partial
    divergence: "Exact at every multi-index -- every term is a named function of the family and the
      equation is the source's own display in mixed Fourier coefficients -- with the same recorded
      conditionality as `RegProfileSolution` and for the same reason: the claim that
      `unregQuad W t a alpha` IS the `alpha`-th velocity moment of the `alpha = 0` term rests on
      `isVelocityMomentFamily_unregQuad`'s license `hcomm` (`GATE-E`). The structure is well-formed
      and nothing in it is false either way -- `heqn` is a field and `unregQuad` a definition -- so
      it is the interpretation that is conditional. `heqn` is also `HasDerivAt` pointwise in
      `(k, eta)` rather than a.e., for the reason `Nonlinear.IsDtCoeff`'s docstring gives."
  - label: thm:P15a-uniqueness
    declaration: unreg_diff_hasDerivAt
    status: partial
    source: p15a-cauchy-repair
    divergence: "The difference equation of `thm:P15a-uniqueness`, derived at **every** multi-index,
      but stated pointwise in the frequency `(k, eta)` rather than as an identity of coefficient
      fields, because `shearDot` is a `tsum` and the five summability hypotheses that make the
      three-term bilinear splitting non-vacuous are statements at a fixed frequency. The two
      `Fin d`-indexed brackets of the blueprint's display are written with `M4`'s name `dtMoment`,
      per the blueprint's own amendment."
  - label: eq:P15a-uniqueness-class
    declaration: unreg_diff_hasDerivAt
    status: partial
    source: p15a-cauchy-repair
    divergence: "Same declaration, same pointwise-in-`(k, eta)` narrowing: this is P15a item 28's
      `hlin`/`hdiff` pair for the unregularized equation, derived instead of assumed, with the
      summability of each shear sum carried explicitly because a `tsum` of a non-summable family is
      Mathlib's junk value `0`."
tags:
  - landau-damping
  - p15
  - p15a
  - profile-equation
  - velocity-moments
---

# `LandauDamping/Limit/Profile/Unreg.lean`

P10 Layer D: `eq:unreg-profile`, exact at every velocity moment, and its difference equation.

## Main definitions

- `unregQuad` — the quadratic term of `eq:unreg-profile` at the `alpha`-th moment,
  `shearDot t (bareFieldCoeff W (a 0) t) (dtMoment t a alpha)`.
- `UnregProfileSolution` — the unregularized solution concept: the same six data fields as
  `RegProfileSolution`, and `heqn` with **no** binder for the quadratic term and no naming equation.

## Main theorems

- `bareFieldCoeff_sub_fun`, `dtMoment_sub` — two linearities that cost nothing: the first packages
  the landed pointwise `Limit.bareFieldCoeff_sub` as a function identity, the second is `ring`
  coordinatewise.
- `unregQuad_zero` — the `alpha = 0` collapse, a one-line corollary of `dtMoment_zero` under the
  shear.
- `isVelocityMomentFamily_unregQuad` — `unregQuad W t a` names the velocity moments of the
  `alpha = 0` term; `isVelocityMomentFamily_shearDot_dtMoment` at `E = F[a_0]`.
- `unreg_diff_hasDerivAt_of_heqn` — the algebra of item 22 with the two equations supplied pointwise, for raw coefficient families rather than solution structures; factored out so that `Limit.unregOn_diff_hasDerivAt` (`Limit/Profile/UnregOn.lean`) reuses it instead of duplicating the proof.
- `unreg_diff_hasDerivAt` — the difference equation at **every** multi-index: `HasDerivAt.sub` of
  two `heqn`s, then the three-term bilinear difference (once only — there is no regularizer index to
  difference).
- `bareFieldCoeff_eq_zero_of_homogeneous`, `unregProfileSolution_of_zeroMode`, `unregProfileSolution_zero` — the `GATE-D(b)` witnesses.

## Mathematical role

`eq:unreg-profile` is `eq:reg-profile` with **no Gaussian symbol anywhere**, and `S_eps` is the only
operation of the blueprint's closure table that does not commute with `d_eta^alpha`. With it gone the
moment expansion is the single affine remainder of item 2 — no `Finset.Iic` sum at all — which is why
this is the packet's cleanest deliverable: `unregQuad` is the honest `alpha`-th velocity moment of
`F[f].D_t f` rather than a binder.

`unreg_diff_hasDerivAt` is precisely P15a item 28's `hlin`/`hdiff` pair, **derived instead of
assumed**, so the whole of `thm:P15a-uniqueness` reduces to a Grönwall plus P15a items 12/24/26 with
no equation carried as a hypothesis anywhere.

## Downstream users

`thm:P15a-uniqueness` (P15a Layer H, not yet written) and `thm:P15-limit`'s equation clause, which
this module makes available with no bundle carrying it.

## Compatibility notes

- **Blueprint item 20's first half is `dtMoment_zero`, not a separate computation**, and its second
  half is `Profile/Moments.lean`'s `iteratedCoordDerivX_dtMul` (item 2 restated at `dtMoment`), cited
  rather than duplicated. `Limit.bareFieldCoeff_sub` is likewise landed
  (`Limit/FieldApplications.lean`, `cor:P15-field-appl`(b)'s first step) and is cited;
  `bareFieldCoeff_sub_fun` only repackages it as a function identity, which is the shape
  `shearDot_sub_field` consumes.
- **Truncated `N` subtraction, both forms.** `alpha - Pi.single j 1` in `dtMoment` is discharged by
  `dtMoment_zero`; the `Finset.Iic` form does not arise here at all, because there is no `sigma_eps`.
  On the regularized side both discharges are required and neither subsumes the other — see
  `Docs/formalization_map/modules/landaudamping_limit_profile_moments.md`.
- **No integrability anywhere.** `bareTrace` is *evaluation* at `eta = t.k`, not a convolution, so
  the field's linearity in its datum is hypothesis-free — unlike the regularized twin
  `FieldTrace.fieldCoeff_sub`, which needs `0 < eps`, fibre measurability and `MixedCoeffL2` at both
  arguments because a Bochner integral must be split. The difference equation therefore needs only
  the summability of the three shear sums.
- The `GATE-D(b)` witness is easier here than on the regularized side: `bareTrace` is evaluation, so
  at `k != 0` the homogeneity hypothesis applies directly and at `k = 0` the `k_j` prefactor
  vanishes.

## Deferred tasks

- `hcomm` — register entry `MATH-P10-shear-momentderiv`, shared with
  `Profile/QuadMoment.lean`. It is inherited, not created here: `isVelocityMomentFamily_unregQuad` is
  the vector shear closure at `E = F[a_0]`.
