---
module_path: LandauDamping/Limit/CauchyRepair/RegSymbol.lean
import_path: LandauDamping.Limit.CauchyRepair.RegSymbol
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - regularizer-symbol
  - multiplier
  - streaming-operator
---

# `LandauDamping/Limit/CauchyRepair/RegSymbol.lean`

P15a Layer H-E items 49–50: the two conventions of `GATE-F-bis` for the `sigma_eps`-derivative
multiplier, and the streaming shear measured one Sobolev order lower — the packet's one genuinely
new inequality.

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `sobolevNormQ_sepsDerivSymbol_mul_le` — **`GATE-F-bis` branch (ii)**, the bracket-gain form:
  `||(d^gamma_eta sigma_eps) . c||_{H^q} <= Sigma^{(|gamma|)} ||c||_{H^{q-|gamma|}}`, with finiteness
  of the left-hand side. It **gains `|gamma|` Sobolev orders**, which is what pays for the order
  `D_t` loses at the `gamma != 0` Leibniz remainders of `sepsMoment`.
- `sobolevNormQ_sepsDerivSymbol_mul_le_multiplier` — **`GATE-F-bis` branch (iii)**, the
  bracket-dropped multiplier form: `... <= Sigma^{(|gamma|)} ||c||_{H^q}`. Gains nothing, costs
  nothing; all that is wanted at `gamma = 0`, where `eq:P15a-exact-cancel` does the work instead.
- `summable_shear_dtMul_of_summable` — summability transfers from the datum's lattice family to the
  streaming bracket's, `Nonlinear.dtSymbol_shift` making the symbol an `l`-independent constant.
- `shearDot_singleField_dtMul` — `lem:P15a-divfree` on one component: the single-component scalar
  shear of `D_t g` is the **outer**-frequency symbol times the single-component scalar shear of `g`.
  Needs no summability (`tsum_mul_left` is unconditional).
- `shearDot_dtMul_eq_sum_singleField` — the streaming shear decomposed with the symbol outside the
  `Fin d`-sum.
- `sobolevNormQ_shearDot_dtMul_le` — **item 50**:
  `||Phi . D_t g||_{H^{q_0-1}} <= (1+|t|) . (the vector product estimate's bound on
  ||Phi . g||_{H^{q_0}})`. The datum is measured at order `q_0`, not `q_0 + 1`.

## Mathematical role

**Item 49 was already landed and is instantiated, not built.** `Limit.sobolevNormQ_symbol_mul_le`
(`CauchyRepair/Streaming.lean`, written for the streaming symbol at `n = 1`) is the blueprint's item
49 at a general symbol and a general **signed** exponent, so the two declarations here are its
instantiations at `d^gamma_eta sigma_eps` — which is where `GATE-F-bis` is actually spent.

`GATE-F-bis` amends P10's `GATE-F`, which fixed the convention as branch (iii) alone on the ground
that "Layer M as scoped needs no bound at all". Both forms are landed facts about `sigma_eps`
(`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le` and `..._le_one`,
`Base/FieldTrace/FiberSobolev/SymbolDeriv/SigmaDeriv.lean`), so this module names **both** and a
consumer cites whichever mechanism its summand has. With (iii) alone the `gamma != 0` summands are
not controllable at all: dropping the bracket drops precisely the gain that pays for the lost
derivative, and the exponent count that closes is `q_0 - |gamma| + 1 <= q_0` for `|gamma| >= 1`.

**Both constants are `eps`-free** — `GaussianSymbol.SigmaConst d n` takes no `eps` argument, and the
only hypothesis on `eps` is `0 < eps`. That is what keeps the regularized estimates `eps`-uniform,
which is the whole content of `prop:P15a-cauchy-repaired`.

Item 50's mechanism is `lem:P15a-divfree`: `Nonlinear.dtSymbol_shift` moves the streaming symbol from
the **inner** (shifted) frequency to the **outer** one, where it is a plain Fourier multiplier of
order one and item 49 prices it at `(1+|t|) <k,eta>`. The alternative — pricing `D_t` on the data
first, by `Limit.sobolevNormQ_dtMoment_le` — costs one Sobolev order **on `g`**; item 50 costs one
order on the left-hand side instead, which is the form the `gamma != 0` Leibniz remainders need,
since there item 49(ii)'s bracket gain is what refunds it.

## Downstream users

`prop:P15a-cauchy-repaired`'s regularized `Lin` bound (P15a Layer H-E items 51–52, not yet written).

## Compatibility notes

- **Item 50's right-hand side has the per-component shape of item 31, not the scalar shape of item
  23, and that is a disclosed divergence from the blueprint's display.** The outer streaming symbol
  `i(eta - t k)_j` carries the component index, so the `j`-sum cannot be collapsed before the shear
  is decomposed — blueprint finding **N3** recurring one layer down. The two shapes differ by the
  `l^2`-triangle inequality `sqrt(sum_l (<l>^{q_0} sum_j ||E(l)_j||)^2) <= sum_j sqrt(sum_l
  (<l>^{q_0} ||E(l)_j||)^2)`, so the landed form is the larger bound and dominates the blueprint's
  display term by term.
- Item 50's `(1 + |t|)` is finding **M1**'s factor: the source's `|p(xi)| <= <xi>` drops it. It is
  the same `(1 + |t|)` that `Limit.sobolevNormQ_dtMoment_le` carries, from the same source, so no
  fourth spelling of a `(1+t)` power is introduced.
- `ht : 0 <= t` is carried in item 50 for interface fidelity with `shearDot_sobolevNormQ_le` and is
  unused: `1 + |t|` and `jbr t` are both even in `t`.
- `1 <= q_0` and `d/2 < q_0` are derived inside the deps from `q0Admissible` and
  `LDParameters.hd : 1 <= d`, never assumed.

## Deferred tasks

- **Items 51–52 (`prop:P15a-cauchy-repaired` proper) are not here.** What blocks them is not any of
  the estimates in this module but the *discharge* of the field slots `hE1`/`hE2` at
  `E := fieldCoeff eps W (h 0) t`: an `eps`-uniform mode-sum bound for the **regularized** field in
  terms of `||h||_{X_low}` does not exist in this repository, and the one landed regularized-field
  mode bound (`FieldTrace.coeffFieldMode_bound`) has an `eps`-dependent constant that diverges as
  `eps -> 0`. The route and the measurement are recorded on
  `Docs/formalization_map/modules/landaudamping_limit_profile_algebramoment.md` and on
  `MATH-P15-cauchy-derivloss`.
- Item 51 additionally needs a `sepsMoment` Sobolev bound (the `Finset.Iic alpha` Leibniz sum of the
  two estimates above, whose constants collapse by
  `Nonlinear.sum_multiChoose_mul_SigmaConst_le_GammaConst`) and a variant of
  `Limit.re_coeffPairing_shearDot_dtMul_eq_comm` in which the real multiplier `sigma_eps` has been
  moved across the pairing, so that the exact cancellation applies at `w := Seps eps (h alpha)`
  rather than at `h alpha`. Neither is written.
