---
module_path: LandauDamping/Limit/Classes.lean
import_path: LandauDamping.Limit.Classes
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: def:P15-Xlow
    declaration: xlowNorm
    status: partial
    divergence: "`X_low` is the sum of the per-multi-index Sobolev norms rather than the
      square root of the sum of their squares, matching the landed `Ener_eps`/`enerFun`
      convention; the two are equivalent up to the factor `sqrt(#{alpha : |alpha| <= floor m})`
      and every conclusion P15 draws from `X_low` is invariant under that equivalence."
  - label: eq:P15-q0
    declaration: q0Admissible
    status: proved
  - label: def:P15-Xmid
    declaration: xmidNorm
    status: partial
    divergence: "`p_mid` is pinned to the source's own suggested value `q_0+d+1` rather than
      left as any real satisfying the source's `p_mid >= N_0+d = 1+d`, which is too weak for
      the use made of `X_mid`; and the inequality `p_mid < sigma+1` that the interpolation
      needs is carried as an explicit predicate `pmidAdmissible` rather than derived, because
      `ass:P01-params` implies it only for `d <= 15` (at `q_0 = d+1` it reads `2d+1 < sigma`
      while `hsigma` gives only `sigma > d+16`)."
  - label: eq:P15-pmid
    declaration: pmidOf
    status: proved
  - label: def:P15-Xscat
    declaration: xscatNorm
    status: partial
    divergence: "stated without the `LDParameters` argument the source's display carries, since
      the cutoff is `N_scat` and no parameter of `P` enters the definition; the standing
      hypothesis `N_scat + 1 <= floor m` is imposed at each use site rather than in the
      definition."
tags:
  - landau-damping
  - p15
  - function-spaces
---

# `LandauDamping/Limit/Classes.lean`

The three P15 classes `X_low`, `X_mid`, `X_scat` of `sec:P15-Xlow`, all built on the one carrier
`weightedCoeffSq` at a `MixedWeight` that `Ener_eps` already uses, and differing only in which
weight and which multi-index set.

## Main definitions

- `sobolevNormQ` — the Gevrey-free Sobolev norm `sqrt (weightedCoeffSq (sobolevWeight q) a).toReal`
  at a single multi-index; `gevreyNormB`'s shape with the Gevrey weight removed.
- `xlowNorm` — `def:P15-Xlow`, the sum of `sobolevNormQ q` over `|alpha| <= floor m`.
- `q0Admissible` — `eq:P15-q0`, the admissible low order: `d < q_0` and `q_0 < sigma+1`.
- `pmidOf` — `eq:P15-pmid`, the pinned intermediate order `q_0 + d + 1`.
- `pmidAdmissible` — `q0Admissible` plus `p_mid < sigma+1`, the inequality the Hölder
  interpolation needs and `ass:P01-params` does not supply in every dimension.
- `s3Admissible` — `q0Admissible` plus `p_mid + d + 1 <= sigma + 1`, one further Cauchy–Schwarz
  order of head-room, which is what the `L¹` half of the fibre `S3` bundle at the intermediate
  weight costs (`Limit/RegLicence/S3Fibre.lean`).
- `xmidNorm` — `def:P15-Xmid`, `xlowNorm` at `pmidOf q0 d`.
- `xscatNorm` — `def:P15-Xscat`, Sobolev order `0` on the truncated index set `|alpha| <= N_scat`.

## Main theorems

- `sobolevNormQ_def`, `sobolevNormQ_nonneg`, `sobolevNormQ_neg`, `sobolevNormQ_zero_field` — the
  hypothesis-free algebra of the single-index norm.
- `sobolevNormQ_add_le`, `sobolevNormQ_sub_le` — subadditivity at the **sharp** constant `1`, from
  `CylinderFourier.coeffNorm_add_le`; both fields are assumed to have finite functional, without
  which the left side can be finite while the right side collapses to the junk value `0`.
- `xlowNorm_def`, `xlowNorm_nonneg`, `xlowNorm_add_le`, `xlowNorm_sub_le` — the same, summed.
- `q0Admissible.lt_of_dim`, `q0Admissible.lt_sigma_add_one`, `q0Admissible.pos` — projections.
- `dim_lt_sigma` — `d < sigma`, from `hsigma : b+d+10 < sigma` and `hb : 6 < b`.
- `q0Admissible_dPlusOne` — the canonical choice `q_0 := d+1` is admissible.
- `q0_add_one_le_pmidOf`, `pmidOf_nonneg` — `q_0 + 1 <= p_mid` and `0 <= p_mid`, the two order
  facts every descent step and every `hPw` slot consumes.
- `hside_pmidOf` — **the whole mathematical content of the P19 Layer B Coulomb repair**:
  `bareFieldCoeff_mode_sum_le`'s finiteness side condition `d/2 < P_w + gamma_W - N`, read at
  `P_w := p_mid` and `(N : R) = q_0 + 1`, is `d/2 < d + gamma_W` — true in every dimension for
  every `gamma_W >= 1`, with no further hypothesis. At `P_w := q_0` the same condition is
  `gamma_W > d/2 + 1`, which is false at `d = 3`, `gamma_W = 1`. See
  `Limit/CauchyRepair/Coulomb.lean` and register entry `MATH-P15a-uniqueness-coulomb`.
- `q0_lt_pmidOf`, `pmidAdmissible.q0`, `pmidAdmissible.lt_sigma_add_one`, `pmidAdmissible_of` —
  the intermediate-order API.
- `pmidAdmissible_dPlusOne` — **inhabitation**: `q_0 := d+1` is `pmidAdmissible` whenever
  `d <= 15`, hence in every dimension the source is about. Recorded as its own lemma so the
  abstraction is not silently uninhabited (`run_acceleration.md` §8.4).
- `s3Admissible.q0Admissible`, `s3Admissible.pmid_add_succ_le`, `s3Admissible.pmidAdmissible` —
  the projections, including that `s3Admissible` is strictly stronger than `pmidAdmissible`.
- `s3Admissible_dPlusOne` — **inhabitation**: `q_0 := d+1` is `s3Admissible` whenever `d <= 7`
  (at that choice the condition reads `3d + 2 <= sigma` against `hsigma`'s `sigma > d + 16`),
  hence in every dimension the source is about.
- `xmidNorm_def`, `xmidNorm_nonneg` — the intermediate norm's algebra.
- `xscatNorm_def`, `xscatNorm_nonneg`, `xscatNorm_add_le`, `xscatNorm_sub_le` — the scattering
  norm's algebra.

## Mathematical role

`sec:P15-Xlow` needs three norms weaker than `Ener_eps` in three different ways: `X_low` drops the
Gevrey exponential (so that the regularizer error can be made small in it), `X_mid` sits strictly
between `X_low` and `Ener_eps` (so that the two can be interpolated), and `X_scat` additionally
truncates the moment index set (so that the scattering argument closes on a merely *bounded*
energy). All three are the same `weightedCoeffSq` functional at a different `MixedWeight`, which is
why the whole packet stays on one carrier.

## Downstream users

`LandauDamping/Limit/Domination.lean` (the comparison with `enerFun` and the interpolation),
`LandauDamping/Limit/FieldModeSum.lean` (the joint Sobolev norm on the right of `lem:P15-field`),
and the scattering and damping layers.

## Compatibility notes

The **sum-of-norms** convention is the landed `Ener_eps`/`enerFun` one, not the source's
`(sum of squares)^{1/2}`. This is fixed once, here, and every P15 statement uses it; mixing the two
inside one packet is what would not be invariant.

`sobolevWeight q : MixedWeight d d` comes from `AnalysisBase`
(`HarmonicAnalysis/Cylinder/Weighted/Sobolev.lean`) and is `fun k eta => mixedBracket k eta ^ q`,
with `q` a real `rpow` exponent.

## Deferred tasks

None. The `d <= 15` hypothesis of `pmidAdmissible_dPlusOne` — and the `d <= 7` hypothesis of
`s3Admissible_dPlusOne` — is not a deferral: it is the honest range in which `ass:P01-params`
implies the inequality at the canonical choice `q_0 = d+1`, and `pmidAdmissible_of` (resp. the
`s3Admissible` anonymous constructor) lets any caller supply the inequality directly instead.
