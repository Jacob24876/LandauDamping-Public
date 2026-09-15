---
module_path: LandauDamping/Limit/CauchyRepair/FieldXlow.lean
import_path: LandauDamping.Limit.CauchyRepair.FieldXlow
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: eq:P15a-aniso-sup
    declaration: bareFieldCoeff_l1_le_xlowNorm
    status: partial
    divergence: "The conclusion is the source's, at the source's constant shape, but the signature
      adds `hq : d < 2 * Nat.floor P.m`. That is the landed idiom for `ass:P01-params`'s `m > d/2`
      at the *integer* order `floor m`, and it is NOT derivable from `LDParameters.hm : (d:R)/2 <
      P.m`: at `d = 1`, `m = 3/5` the real bound holds while `d < 2 * floor m` reads `1 < 0`. Every
      consumer of `bareFieldCoeff_mode_sum_le` in this repository carries it for the same reason.
      The sup-norm half of `eq:P15a-aniso-sup` is NOT restated here and is NOT free: it is the
      landed `pullbackField_WNinf_le_uniform` at `N = 0`, which additionally requires `ht : 0 <= t`
      (this theorem needs no sign condition) and a moment summability
      `hS : forall j m, Summable (fun k => ||E-hat(t,k)_j|| . latticeNorm k ^ m)` at EVERY order
      `m`, whereas `X_low` controls the single order `q_0`. The `m`-wise instance follows from this
      theorem at `N := m`; the `forall m` quantifier does not, so a consumer of the sup half carries
      a real discharge obligation rather than a corollary."
  - label: eq:P15a-aniso-Hq0
    declaration: bareFieldCoeff_l2_weighted_le_xlowNorm
    status: partial
    divergence: "The source states this as a bound on `||F[h](t)||_{H^{q_0}_{z,v}}`, which is
      `+infinity` for every nonzero field because the free-transport pullback of a torus function is
      not square-integrable over `T^d x R^d`; the Lean statement is the source's own Step-4
      intermediate bound, on the `l^2_k(<k>^{q_0})` field mode sum (equivalently
      `||E[h](t)||_{H^{q_0}(T^d)}`), which is what every consumer in the source's proof actually
      uses. Blueprint finding M3, register entry `MATH-P15a-aniso-Hq0`. Two further recorded
      departures, neither a weakening: `hq : d < 2 * Nat.floor P.m` is added for the reason given on
      `bareFieldCoeff_l1_le_xlowNorm`; and the constant `fieldL2Const` carries a factor
      `sqrt(#{alpha : |alpha| <= floor m})` that the blueprint's displayed constant omits, being the
      cost of the finite-`alpha` Cauchy-Schwarz used in place of a countable `l^2` Minkowski
      inequality that neither repository has -- the source's Step 4 states only `<= C||h||_{X_low}`
      with `C = C(d, q_0, C_W, gamma_W)`, which `fieldL2Const` is."
tags:
  - landau-damping
  - p15a
  - field-bound
  - x-low
---

# `LandauDamping/Limit/CauchyRepair/FieldXlow.lean`

P15a Layer E: the two **unconditional** `X_low` field bounds of `lem:P15a-aniso` — one in `ℓ^1_k`,
one in `ℓ^2_k` with the `<k>^{q_0}` weight. Both are instantiations of the landed
`bareFieldCoeff_mode_sum_le`; neither needs a threshold on `gamma_W`.

## Main definitions

- `fieldL2Const` — the `ℓ^2` field constant
  `C_W . 2^{gamma/2} . C_sup(d,q,0,0,Pw) . sqrt(#{alpha})`, with its own positivity lemmas.

## Main theorems

- `fieldL2Const_def`, `fieldL2Const_pos`, `fieldL2Const_nonneg` — the constant's algebra.
- `bracket_rpow_add_mul_norm_bareFieldCoeff_le_of_trace` — `lem:P15-field` Step 3 at an arbitrary
  trace: the symbol bound (`latticeNorm_rpow_neg_le`, `abs_intCast_le_latticeNorm`,
  `norm_bareFieldCoeff`) folded into a hypothesized Step 2, giving
  `<k>^{q_0+gamma_W}||E[b](k)_j|| <= C . S_k`. This is the internal `hstep3` of
  `bareFieldCoeff_mode_sum_le_of_trace`, which that module does not export, restated here rather
  than re-landed there. Step 2 itself is `Limit.bracket_rpow_mul_norm_bareTrace_le`, exported from
  `Limit/FieldModeSum.lean` (2026-08-30; it used to be a `private` copy in this file).
- `bareFieldCoeff_l1_le_xlowNorm_of_trace`, `bareFieldCoeff_l2_weighted_le_xlowNorm_of_trace` — the
  two conclusions below, stated for an arbitrary coefficient field `b` whose trace obeys Step 2
  against the moment family `a`. The landed forms are their `b := a 0` instances.
- `bareFieldCoeff_l1_le_xlowNorm` — `eq:P15a-aniso-sup` on the coefficient side: the unweighted
  `ℓ^1_k` field mode sum is bounded by `fieldSumConst d (floor m) 0 q_0 C_W gamma_W` times
  `||h||_{X_low}`, uniformly in `t`, with the side condition `d/2 < q_0 + gamma_W` free from
  `q_0 > d` and `gamma_W >= 1` alone.
- `bareFieldCoeff_l2_weighted_le_xlowNorm` — the replacement for the false `eq:P15a-aniso-Hq0`:
  the `ℓ^2_k(<k>^{q_0})` field mode sum, bounded by `fieldL2Const` times `||h||_{X_low}`. The proof
  dominates `<k>^{q_0} <= <k>^{q_0+gamma_W}` **termwise** rather than summing a lattice series,
  which is why there is no threshold on `gamma_W` — exactly the source's Step 4.

## Mathematical role

These are the two field-side factors of the anisotropic product estimate that repairs
`lem:P15a-product` (blueprint finding M3, GATE-A branch (i)). Together with
`CauchyRepair/MixedNorm.lean`'s `ℓ^1_k L^2_eta` norm on the smooth factor they close sub-gap (b) of
`MATH-P15-cauchy-derivloss` with **no** hypothesis on `gamma_W` beyond the standing `gamma_W >= 1`,
in every dimension including Coulomb at `d = 3`. The isotropic route the tex writes needs
`gamma_W > d/2`, which fails at `gamma_W = 1, d >= 2` — i.e. in the physical case.

Note that `MATH-P15-cauchy-derivloss`'s own `why:` text records this threshold as
`gamma_W > d/2 - 1`; that is off by the `grad` in `E = -grad W * rho` and must be corrected to
`gamma_W > d/2` when the entry is restated (`ass:P00-potential` as the tex states it,
`|k||W(k)| <= C_W<k>^{-gamma_W}`, already carries the gradient).

## Downstream users

Blueprint item 23 (`shearDot_sobolevNormQ_le`, `Limit/CauchyRepair/Product.lean`) and item 27
(`commCoeff_bound_at_background`, `Limit/CauchyRepair/Commutator.lean`), **both landed**. Item 23's
two field-coefficient summabilities `hE1`/`hE2` are what `bareFieldCoeff_l1_le_xlowNorm` and
`bareFieldCoeff_l2_weighted_le_xlowNorm` discharge; item 27 goes directly to the landed
`bareFieldCoeff_mode_sum_le` at `N := q_0 + 1` rather than through this file, because it needs the
`⟨k⟩^{q_0+1}`-weighted mode sum rather than either of the two orders landed here.

## Compatibility notes

- **`hvel` widened 2026-09-06** (`MATH-R9-limit-class-membership` item (b1)). The naming-predicate
  slot of `bareFieldCoeff_l1_le_xlowNorm` and `bareFieldCoeff_l2_weighted_le_xlowNorm` was
  `IsVelocityMomentFamily`; it is now the truncated
  `Limit.IsVelocityMomentFamilyOn (multiIndexLeDeg d floor(P.m))`, which is all the underlying trace
  step `FieldTrace.fiber_sup_le_moment_sum_on` ever read. Strictly more general -- a caller holding
  the full predicate supplies `Limit.isVelocityMomentFamilyOn_of_full _ h` -- and every conclusion
  is unchanged. The motive is that `Limit.UnregClass.hareg` is finite-order since the same date, so
  the naming identity of a DIFFERENCE of two class members is available only on the retained range.

- Both theorems reuse the landed `Limit.bareFieldCoeff_mode_sum_le_of_trace` and the exported
  helpers `fibreSq`, `fibreSq_nonneg`, `summable_fibreSq_and_tsum`,
  `sobolevGevreyWeight_zero_zero`, `summable_finsetSum`, `bracket_rpow_mul_norm_bareTrace_le` from
  `Limit/FieldModeSum.lean`. The `hstep3` termwise trace/symbol bound is not exported there and is
  restated here as `bracket_rpow_add_mul_norm_bareFieldCoeff_le_of_trace`.
- **The `_of_trace` shape (2026-08-30, P15 Layer D item 7').** Every theorem in this file now comes
  in two forms: a `..._of_trace` form for an arbitrary coefficient field `b` whose trace obeys
  `lem:P15-field` Step 2, and the landed form at `b := a 0`, which is that form with Step 2
  discharged by `bracket_rpow_mul_norm_bareTrace_le`. **The landed statements are unchanged and no
  `alignment:` row moved**; only their proofs did. The generalization is what lets the
  *regularized* field reuse them with the same constants and no `eps`
  (`Limit.fieldCoeff_l1_le_xlowNorm`, `Limit.fieldCoeff_l2_weighted_le_xlowNorm`,
  `Limit/RegFieldModeSum.lean`).
- **`hq : d < 2 * Nat.floor P.m` is an added hypothesis, not a silent one.** See the divergence
  rows: `LDParameters.hm` is a bound on the *real* `P.m` and does not survive the floor. This is a
  fact about the landed parameter bundle, not about P15a, and it is why every existing consumer of
  `bareFieldCoeff_mode_sum_le` in `Limit/` carries the same hypothesis.
- Regime: every real `t`, no sign condition, no horizon, no regularization parameter. The trace is
  evaluated at the moving point `eta = t.k`, which is legitimate because
  `fiber_sup_le_moment_sum` is pointwise in `eta` rather than an `sSup`.

## Deferred tasks

None in this module. The `MATH-P15a-aniso-Hq0` register entry records the source-level defect these
two theorems route around, and must carry `claims_absent:` on `||F||_{H^{q_0}_{z,v}}`.
