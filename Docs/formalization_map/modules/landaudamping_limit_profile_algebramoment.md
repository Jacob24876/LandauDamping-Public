---
module_path: LandauDamping/Limit/Profile/AlgebraMoment.lean
import_path: LandauDamping.Limit.Profile.AlgebraMoment
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: prop:P15-cauchy
    declaration: regQuadMoment_sub_regQuadMoment
    status: partial
    divergence: "The five-term bilinear-difference display of `prop:P15-cauchy`'s proof at EVERY
      multi-index, term for term and in the source's own order, but stated **pointwise in
      `(k, eta)`** rather than as an identity of coefficient fields, because `shearDot` is a `tsum`
      and the five summability hypotheses that make the regrouping non-vacuous are statements at a
      fixed frequency. The five hypotheses are `beta`-indexed families rather than single
      `Summable`s, because the outer `Finset.Iic alpha` sum reads its argument family at every
      `alpha - gamma`."
  - label: eq:P15-diff-eqn
    declaration: diffLinMoment
    status: partial
    divergence: "`Lin(t)[h]_alpha`'s three terms are quoted from the source term for term, each
      carrying `eq:reg-profile`'s minus sign; as in the landed `diffLin`, the blueprint's `eps'`
      parameter is dropped because no term of `Lin(t)[h]` mentions it -- every `S_eps` here carries
      the index `eps`."
  - label: eq:P15-diff-eqn
    declaration: diffRemMoment
    status: proved
  - label: eq:P15-diff-eqn
    declaration: diff_hasDerivAt_moment
    divergence: "Carries, since the 2026-08-22 truncation of `RegProfileSolution` (GATE P20-B
      branch (B-gamma)), an explicit `halpha : alpha in multiIndexLeDeg d floor(P.m)`, because the
      two bundles' `heqn` fields hold only on that finite range. Register entry
      `DEC-P20-moment-construction`."
    status: partial
    divergence: "The difference equation is derived at every multi-index -- the `alpha = 0`
      restriction of the landed `diff_hasDerivAt` is removed -- but the statement is pointwise in
      `(k, eta)`, inheriting the eight summability hypotheses (five `beta`-indexed families plus
      three background ones) of `regQuadMoment_sub_regQuadMoment` and `regBg_sub_regBg`. Nothing
      here is conditional on `GATE-E`: no step asks `regQuadMoment` to BE a velocity moment, only
      to be the definition it is."
tags:
  - landau-damping
  - p15
  - p15a
  - bilinear-difference
  - gronwall-input
---

# `LandauDamping/Limit/Profile/AlgebraMoment.lean`

P15a Layer H-E items 47–48: the five-term bilinear difference of `prop:P15-cauchy`'s proof, and
`eq:P15-diff-eqn` with it, at **every** velocity moment. This is the general-`alpha` extension that
`Limit/Profile/Algebra.lean`'s own "Deferred tasks" named and that P10's item 14 declined as
"bookkeeping, not new mathematics".

## Main definitions

- `diffLinMoment` — `Lin(t)[h]_alpha`, the part of the difference equation linear in `h = b - b'`,
  at every multi-index: the landed `diffLin` with `Seps`/`dtMul` replaced by
  `sepsMoment`/`dtMoment`.
- `diffRemMoment` — `Rem(t)_alpha`, the regularizer-difference remainder, built purely from `b'`.

## Main theorems

- `sepsMoment_sub_of_pointwise` — the one splitting lemma the outer `Finset.Iic alpha` sum runs on;
  needs no summability, the sum being finite.
- `sepsMoment_sub`, `sepsMoment_sub_fun` — **item 47**: `sepsMoment` is subtractive in the moment
  family, at one index and as an identity of families.
- `dtMul_sub_fun` — the streaming bracket of a difference of fields, unfolded to the spelling the
  landed `diffRem` inlines.
- `fieldCoeff_sub_fun` — `FieldTrace.fieldCoeff_sub` packaged as a function identity, which is the
  shape `shearDot_sub_field` consumes.
- `regQuadMoment_sub_regQuadMoment` — **item 48a**, the five-term bilinear-difference display at
  every multi-index.
- `diffLinMoment_zero`, `diffRemMoment_zero` — the `alpha = 0` collapses **are** the landed
  `diffLin` / `diffRem`, so the generalization is checked against what it generalizes rather than
  asserted to agree with it.
- `diff_hasDerivAt_moment` — **item 48c**, `eq:P15-diff-eqn` at every multi-index, derived rather
  than assumed.

## Mathematical role

The telescope is the same five terms as `Limit/Profile/Algebra.lean`'s, with the two inner operators
replaced by their moment versions. Writing `A_i` for the five intermediate lattice sums, now as
*families* indexed by `beta`,

```
A1 beta = F_eps[b0]  . D_t-moment of S_eps b        A4 beta = F_eps[b'0]  . D_t-moment of S_eps' b'
A2 beta = F_eps[b0]  . D_t-moment of S_eps b'       A5 beta = F_eps'[b'0] . D_t-moment of S_eps' b'
A3 beta = F_eps[b'0] . D_t-moment of S_eps b'
```

the five terms are `sepsMoment eps` of `A1-A2`, `A2-A3`, `A4-A5`, `A3-A4` and the outer symbol
difference on `A5`, telescoping to `sepsMoment eps A1 alpha - sepsMoment eps' A5 alpha`, which
**is** `regQuadMoment eps W t b alpha - regQuadMoment eps' W t b' alpha` by definition.

**`regQuadMoment_zero` is not used anywhere in this module.** That single rewrite is the whole
reason the landed `diff_hasDerivAt` is an `alpha = 0` statement, and removing it is the whole content
of items 47–48. The linearity the `alpha = 0` proof got from `Seps`'s `mul_sub` comes here from
`sepsMoment_sub` (item 47) plus the landed `dtMoment_sub`.

The background half needs **no** new declaration: `regBg_sub_regBg` is already general in its data
slot `g`, so it is instantiated at `g := gradVCoeff D.f0 alpha`.

## Downstream users

`prop:P15a-cauchy-repaired`'s regularized `X_low` Grönwall (P15a Layer H-E items 51–52, not yet
written): `diff_hasDerivAt_moment` is the equation that Grönwall subtracts two copies of, and
`diffLinMoment` / `diffRemMoment` make "what is linear in `h`" visible in the type. See the
**Deferred tasks** section for what the bound on `diffLinMoment` still needs.

## Compatibility notes

- **Placement is forced by an import-direction hazard.** `Limit/Profile/*` already imports
  `Limit/CauchyRepair/Shear.lean` (P10's `GATE-B(a)`), so this module sits on the `Profile/` side and
  may import **nothing** from `CauchyRepair/` except `Shear.lean` — in fact it imports only
  `Limit/Profile/Unreg.lean`, which supplies `dtMoment_sub` and, transitively, `Algebra.lean`,
  `Solution.lean`, `QuadMoment.lean` and `Moments.lean`.
- **Summability makes the statements true, not merely provable**, exactly as in `Algebra.lean`: a
  non-summable family sends `shearDot` to Mathlib's junk value `0`. The five hypotheses are now
  `beta`-indexed and stated for **all** `beta` rather than for `beta <= alpha`: the guarded form is
  what a consumer holds anyway (every consumer's majorant is `beta`-uniform), and it would have to
  be re-threaded through `Finset.Iic`'s membership proof at every use.
- `diffLinMoment_zero` / `diffRemMoment_zero` are the consistency check against the landed `alpha =
  0` declarations, not decoration. They are what makes "this is the same five-term display" a
  theorem.

## Deferred tasks

- **The `xlowNorm` bound on `diffLinMoment` (blueprint items 51–52) is NOT here, and its cost was
  measured while writing this module.** The estimate needs the regularized field's mode sums —
  `sum'_l ||F_eps[h_0](l)_j||` and the `<l>^{q_0}`-weighted `l^2` version — bounded by
  `||h||_{X_low}` **uniformly in `eps`**, and this repository has no such bound. What it has is
  `FieldTrace.coeffFieldMode_bound`, whose constant is
  `(8 pi eps^2)^{-d/4} (1 + eps^{-1})^q e^{1/2}` (`FieldTrace.densityTrace_bound`) and therefore
  **diverges as `eps -> 0`**, which is fatal to a statement whose entire content is uniformity in
  `eps`. The honest route is available and unblocked: `Limit.fieldCoeff_eq_bareFieldCoeff`
  (`Limit/BareField.lean`, by `rfl`) turns every regularized-field question into a bare-field
  question about `Jeps eps a`, and `FieldTrace.integral_thetaepsHeat` (unit mass) plus
  `FieldTrace.thetaepsHeat_nonneg` let the *sup* bound `FieldTrace.fiber_sup_le_moment_sum` already
  used inside `bareFieldCoeff_mode_sum_le` pass through the heat average with **no** constant — so
  the regularized twin of `Limit.bareFieldCoeff_l1_le_xlowNorm` /
  `Limit.bareFieldCoeff_l2_weighted_le_xlowNorm` is provable `eps`-uniformly. It is a new module,
  not a corollary. Recorded on `MATH-P15-cauchy-derivloss`.
- The two moment-family facts about `Jeps eps a` that the *other*, more obvious route would need —
  `IsVelocityMomentFamily (fun alpha => Jeps eps (a alpha))` and the corresponding `S3RegX` — are
  **also absent**, and that route is the one to avoid: the landed
  `FieldTrace.iteratedCoordDerivX_convKernel` moves the derivative onto the **kernel**
  (`d^alpha (Theta_eps * S) = (d^alpha Theta_eps) * S`), which is the opposite of what the moment
  class needs, and moving it onto the data is a fresh differentiation-under-the-integral step.
