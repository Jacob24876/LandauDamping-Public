---
module_path: LandauDamping/Limit/EquilibriumBridge/Embedding.lean
import_path: LandauDamping.Limit.EquilibriumBridge.Embedding
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: lem:P11-sup
    declaration: norm_zeroMode_le_analyticMomentSum
    status: proved
    divergence: "Not a second formalization of `lem:P11-sup` but its single specialization
      `(r, mu, p, k) = (0, lam, 1, 0)`, where the general Sobolev-Gevrey weight
      `<k,eta>^r e^{mu<k,eta>^p}` is the exponent-1 analytic weight `e^{lam<eta>}`; the general
      statement is `FieldTrace.fiber_sup_le_moment_sum` and carries its own divergence rows on
      `landaudamping_base_gevreysymbol_momentsup.md`. The conclusion is divided through by the
      weight at the single point `eta` and then relaxed from `<eta>` to `||eta||`, which loses no
      rate."
tags:
  - equilibrium
  - sup-embedding
  - analytic-weight
  - gevrey
---

# The exponential-weight sup embedding, at the rate the hypothesis carries

## Main definitions

- `analyticMomentSum` — the `Psi`-weighted `L^2` velocity-moment sum `lem:P11-sup` produces, at the zero spatial mode, Sobolev order `0` and Gevrey exponent `1`.
- `physicalMomentSum` — `cleanLD.tex` `thm:MV`'s own displayed left-hand side `sum_{|alpha| <= M} ||e^{lam|grad_v|}(v^alpha f0)||_{L^2_v}`, on the Fourier side: Plancherel turns the physical `L^2_v` norm into the `L^2_eta` norm of `e^{lam||eta||}` times the transform, and the naming equation makes that transform the moment family.

## Main theorems

- `norm_zeroMode_le_analyticMomentSum` — **R3 item 1, the packet's one estimate**: `||a 0 0 eta|| <= C_sup(d,q,lam,1,0) * analyticMomentSum q lam a * e^{-lam||eta||}`. This is `FieldTrace.fiber_sup_le_moment_sum` at `(r, mu, p, k) = (0, lam, 1, 0)`, divided by the weight at `eta`. **No radius is spent**: the rate on the right is the same `lam` the hypothesis carries.
- `sqrt_integral_analyticWeight_le` — the single-moment weight exchange: one `Psi`-weighted `L^2` moment norm is at most `e^{lam}` times cleanLD's own. The entire cost of the smoothed multiplier `e^{lam<grad_v>}` in place of `e^{lam|grad_v|}`.
- `sqrt_integral_le_physicalMomentSum`, `analyticMomentSum_nonneg`, `physicalMomentSum_nonneg` — one moment norm is one summand of cleanLD's sum, and both sums are nonnegative.
- `sobolevGevreyWeight_zero_analytic` — the weight unfolded: at Sobolev order `0`, Gevrey exponent `1` and the zero spatial mode, `Psi(0, eta) = e^{lam<eta>}`, because `<0, eta> = <eta>` (the landed `Background.mixedBracket_zero_eq_jbr`, **not** restated here).
- `exp_jbr_weight_le`, `exp_neg_jbr_le_exp_neg_norm`, `jbr_le_one_add_norm` — the two weight comparisons and their common ingredient: `e^{lam<xi>} <= e^{lam} e^{lam||xi||}` in the hypothesis direction and `e^{-lam<eta>} <= e^{-lam||eta||}` in the conclusion direction, from `<Y> <= 1 + ||Y||`.
- `continuous_jbr_euclid` — `<.>` is continuous on the velocity-frequency space.
- `xToEuclidean_toEuclid_symm`, `continuous_of_comp_xToEuclidean`, `contDiff_of_comp_xToEuclidean` — the `X d -> EuclideanSpace` direction of the change-of-norm transport, which is the direction the coefficient carrier's smoothness has to travel to reach `EquilibriumClass`'s velocity-fibre fields.

## Mathematical role

The blueprint called an exponentially-weighted `L^2`-to-pointwise embedding "the packet's one
genuinely novel estimate" and asked whether an exponential sibling of
`FieldTrace.sobolev_sup_embedding` already existed under another name. **It did.**
`fiber_sup_le_moment_sum` is stated at the *general* Sobolev-Gevrey weight, and Gevrey exponent
`p = 1` at Sobolev order `r = 0` is exactly the exponent-1 analytic weight `e^{lam<eta>}`. So item 1
required no new mathematics, only the specialization, and the module records that finding in its
docstring so a later reader does not re-derive the same estimate a third time.

### Why no radius is spent

`lem:P11-sup` carries its weight on **both** sides: it bounds `Psi(eta) ||a_0(eta)||` by
`Psi`-weighted `L^2` moment norms. Dividing by `Psi(eta)` therefore returns the *full* rate, and the
blueprint's anticipated loss `lam' < lam` does not occur. What buys the embedding is the order
condition `d < 2q` together with moments to order `q + 1` — and `cleanLD.tex`'s own
`M_0 > d/2 + 1` is precisely `d < 2(M_0 - 1)`, so cleanLD's `M_0` is `q + 1` with no strengthening.

### `<eta>` versus `|eta|`

The one weight discrepancy is the smoothing `<eta> = sqrt(1 + ||eta||^2)` of `|eta| = ||eta||`, and
it is harmless in both directions: `||eta|| <= <eta>` makes the conclusion *stronger* in cleanLD's
own spelling, and `<xi> <= 1 + ||xi||` makes cleanLD's hypothesis dominate the smoothed one after a
single factor `e^{lam}`. Consequently the hypothesis consumed downstream (`physicalMomentSum`) is
written in cleanLD's spelling and the smoothing lives entirely inside the constant.

## Downstream users

`Limit/EquilibriumBridge/Datum.lean` (which discharges the `Psi`-weighted integrability from the
`e^{lam0||.||}`-weighted one) and `Limit/EquilibriumBridge/Constants.lean` (which applies item 1
twice, to the family and to its shift).

## Compatibility notes

`||X|| <= <X>` is **not** restated here: it is the landed `LandauDamping.norm_le_jbr`
(`Gevrey/Bracket.lean`), which is in this module's import closure. `continuous_jbr_euclid` *is* a
local copy, because the generic `FieldTrace.continuous_jbr`
(`Base/GevreySymbol/GaussAbsorption.lean`) is **not** in the closure and importing that island for
one line would be worse than the copy.

## Deferred tasks

- `jbr_le_one_add_norm`, `continuous_jbr_euclid`, `continuous_of_comp_xToEuclidean` and
  `contDiff_of_comp_xToEuclidean` mention no Landau-damping object and are promotion candidates:
  register entry `PROM-R3-equilibrium-bridge-general`.
