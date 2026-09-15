---
module_path: LandauDamping/Limit/EquilibriumBridge/Constants.lean
import_path: LandauDamping.Limit.EquilibriumBridge.Constants
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: partial
source: p10a-resolvent-perturbative
alignment:
  - label: ass:P10a-analytic
    declaration: norm_f0_zero_le
    status: proved
    divergence: "The displayed inequality `||f0hat(eta)|| <= C_{f0} e^{-lam0 ||eta||}` is proved at
      the rate `lam0` exactly, with `C_{f0} = bridgeC_f0` an **explicit** linear function of
      `delta0` rather than the source's existential constant -- i.e. stronger than
      `ass:P10a-analytic`, which merely posits `C_{f0}`. What is assumed instead is
      `cleanLD.tex` `thm:MV`'s physical moment bound (`AnalyticMomentDatum` plus
      `physicalMomentSum (q+1) lam0 f0 <= delta0`)."
  - label: eq:P10a-star
    declaration: bridge_hstar
    status: proved
    divergence: "Proved for **every** real `C_W`, with no sign hypothesis, where `thm:MV` assumes
      `C_w > 0`: `bridgeDelta0` divides by `1 + |C_W|` rather than by `C_W`. The threshold depends
      on `(d, q, lam0, C_W)` only, a sub-list of `thm:MV`'s own
      `(C_w, d, s, M_0, m, lam0, lam1, lam2)`."
tags:
  - equilibrium
  - explicit-constants
  - weak-coupling
  - analytic-weight
---

# The explicit constants, the weak-coupling threshold, and the pointwise decay

## Main definitions

- `bridgeC_f0` — `ass:P10a-analytic`'s amplitude, explicitly: `C_sup(d,q,lam0,1,0) * e^{lam0} * delta0`, the embedding constant of `lem:P11-sup`, the weight-comparison factor, and `cleanLD.tex`'s `delta0`, multiplied. **Linear in `delta0`**, which is what makes the threshold one inequality.
- `bridgeCgrad` — the same constant for the **first** velocity moments, larger by `card (multiIndexLeDeg d q)`.
- `bridgeG0` — P13's Gevrey budget `G_0`, explicitly: `bridgeC_f0 + d * bridgeCgrad / (lam0 - lam1)`.
- `bridgeDelta0` — **R3 item 5**, the weak-coupling threshold `e * lam0^2 / (8 (1 + |C_W|) C_sup e^{lam0})`.

## Main theorems

- `bridge_hstar` — **item 5's deliverable**: at `delta0 <= bridgeDelta0` the threshold `eq:P10a-star`, `C_W * C_{f0} < e * lam0^2 / 4`, holds. Because `C_{f0}` is linear in `delta0` this is the solution of one scalar inequality, not a search; and it needs no sign hypothesis on `C_W`.
- `bridgeC_f0_nonneg`, `bridgeCgrad_nonneg`, `bridgeDelta0_pos` — the positivity facts every consumer reads instead of the values.
- `analyticMomentSum_shift_le` — the shifted family's order-`q` weighted moment sum is at most `card * e^{lam0} * delta0`: each shifted index `alpha + beta` has order `<= q + 1`, so its norm is one summand of cleanLD's whole sum.
- `analyticMomentSum_le` — the same bound for the **unshifted** family **without** the cardinality factor, because there the order-`q` sum is a sub-sum of the order-`(q+1)` one. This is what keeps `C_{f0}` — and hence the threshold `delta0` — free of `card`.
- `norm_f0_zero_le_jbr`, `norm_f0_zero_le` — **item 3**: `||f0hat(eta)|| <= C_{f0} e^{-lam0 <eta>}` and its `||eta||` form, which is `ass:P10a-analytic` verbatim, at the rate `lam0` exactly.
- `norm_f0_shift_le_jbr` — **item 3 for the first moments**: the same exponential decay for every `f0 beta` with `|beta| <= 1`, constant `bridgeCgrad`, via the shifted family. The step the datum's second-level naming equation exists for.

## Mathematical role

Turns item 1's estimate into the two things `EquilibriumClass` actually asks for on the amplitude
side: `ass:P10a-analytic`'s pointwise decay (with an *explicit* constant, where the source only
posits one) and `eq:P10a-star`'s smallness.

### Why linearity matters

`bridgeC_f0` is `(embedding constant) * delta0`. The blueprint anticipated that item 5 "is solving
one scalar inequality for `delta0`, not a search", and linearity is why: `bridgeDelta0` is the
threshold divided by that coefficient. Two cosmetic choices make the resulting inequality clean —
`8` in place of `4` so it is strict, and `1 + |C_W|` in place of `C_W` so no sign hypothesis on
`C_W` is needed at all.

### The two moment-sum bounds are deliberately different

Both compare a `Psi`-weighted order-`q` sum against cleanLD's `e^{lam0||.||}`-weighted order-`(q+1)`
sum. For the unshifted family the comparison is a sub-sum, costing only the weight factor
`e^{lam0}`. For a shifted family the indices move, so each term has to be bounded by the *whole*
sum, costing an extra `card (multiIndexLeDeg d q)`. Keeping them apart is what stops the cardinality
factor from reaching `C_{f0}`, and hence from reaching the threshold that `eq:P10a-star` constrains.

## Downstream users

`Limit/EquilibriumBridge.lean` — items 4 (the Gevrey budget, which consumes both decay bounds) and
6 (the constructor, which reads `bridgeC_f0`, `bridgeG0`, `bridgeDelta0` and `bridge_hstar`).

## Compatibility notes

`delta0 >= 0` is never a hypothesis: it is derived from `physicalMomentSum_nonneg` and the displayed
bound wherever it is needed.

## Deferred tasks

- **`AnalyticMomentDatum` is not inhabited in this repository**, so every theorem here is
  conditional on a bundle nothing yet establishes is satisfiable — which is why this page is
  `partial` and not `production`, under `scripts/check_page_status.py`'s witness test. The
  witness that would settle it is the same physical-to-coefficient construction
  `MATH-MAIN-equilibrium-public-bridge` still owes: a Schwartz `f0` (the Gaussian
  `Volterra.Resolvent.witnessGaussian`, whose moment family and `IsVelocityMomentFamily` proof are
  already landed as `Limit.gaussianMomentFamily` / `isVelocityMomentFamily_gaussian`) satisfies
  every field, but the `S3RegX` field for `e^{lam0<eta>}` times a Gaussian is a Schwartz-bundle
  packet of its own and the blueprint did not commission it.
