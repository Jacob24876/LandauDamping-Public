---
module_path: LandauDamping/Limit/CauchyRepair/Streaming.lean
import_path: LandauDamping.Limit.CauchyRepair.Streaming
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - streaming-operator
  - multiplier
---

# `LandauDamping/Limit/CauchyRepair/Streaming.lean`

P15a Layer H-D, second seam: the streaming multiplier `i(eta - t k)_j` costs **exactly one** Sobolev
order, with a `(1 + |t|)` in front, and the moment bracket `dtMoment` splits into one term that pays
that price and one lower moment that pays nothing.

## Main definitions

*(none — this file declares only theorems)*

## Main theorems

- `measurable_dtSymbol_uncurry` — the uncurried streaming symbol is measurable on `coeffMeasure d d`:
  the lattice factor of `CoeffIndex d d` is countable and discrete, so
  `measurable_from_prod_countable_right` reduces it to continuity in `eta` at a frozen `k`.
- `aestronglyMeasurable_symbol_mul` — a Fourier multiplier times a coefficient field is
  a.e.-strongly measurable on `coeffMeasure` when both factors are.
- `weightedCoeffSq_symbol_mul_le` — **a multiplier dominated by `C <k,eta>^n` costs `n` orders**:
  `M_{<.>^q}(mu . g) <= C^2 M_{<.>^{q+n}}(g)`, with no measurability, summability or finiteness
  hypothesis at all (both sides are `[0,infinity]`-valued and the comparison is pointwise under
  `sum'_k int^- d eta`).
- `sobolevNormQ_symbol_mul_le` — the real-valued form, **with the finiteness the consumers need**:
  `M_{<.>^q}(mu . g) != top` *and* `||mu . g||_{H^q} <= C ||g||_{H^{q+n}}`.
- `sobolevNormQ_dtMoment_le` — the moment bracket, priced:
  `||(D_t c)_alpha^j||_{H^q} <= (1+|t|)||c_alpha||_{H^{q+1}} + alpha_j ||c_{alpha-e_j}||_{H^q}`, with
  finiteness of the left-hand side. The first summand is the streaming symbol, priced by
  `norm_dtSymbol_le` at `(1+|t|)<k,eta>` (blueprint finding **M1**); the second is
  `eq:P07-leibniz`'s single remainder, a **lower** moment with no bracket to pay for. `alpha -
  Pi.single j 1` is truncated `ℕ` subtraction and at `alpha j = 0` the second summand dies by its own
  coefficient rather than by a case split.
- `measurable_gradVSymbol_uncurry` — the uncurried coordinate symbol `i eta_j` is measurable on
  `coeffMeasure d d`, by the same countable-discrete reduction.
- `abs_coord_le_norm` — a single Euclidean coordinate is bounded by the norm; the step
  `norm_dtSymbol_le` performs inline, named because `sobolevNormQ_gradVCoeff_le` needs it at the
  unsheared coordinate `eta_j`.
- `sobolevNormQ_gradVCoeff_le` — **the equilibrium bracket `(grad_v f0)_alpha` costs one Sobolev
  order, and nothing else**:
  `||(grad_v f0)_alpha^j||_{H^{q}} <= ||f0-hat_alpha||_{H^{q+1}} + alpha_j ||f0-hat_{alpha-e_j}||_{H^{q}}`,
  with finiteness of the left-hand side. Exactly `sobolevNormQ_dtMoment_le`'s shape and proof at the
  coordinate symbol `i eta_j` in place of the streaming symbol `i(eta - t.k)_j`: `|eta_j| <= ||eta||
  <= <k,eta>`, so the multiplier constant is `1` and there is **no** `t`-factor — `gradVCoeff` is the
  *unsheared* bracket, `eq:P07-leibniz` at the linear factor `eta_j`. It exists so that the
  uniqueness class can carry size and finiteness data about the datum `f0-hat` itself rather than
  about `grad_v f0-hat`, which is what `GATE-H4(beta)`'s invariant asks for.
- `shearDot_dtMoment_split` — **item 42**: `Phi . (D_t c)_alpha = Phi . (D_t c_alpha) + Phi . (alpha_j
  c_{alpha-e_j})_j` at a fixed frequency. **This is the declaration that makes the exact cancellation
  reach every multi-index**: the first summand is precisely
  `re_inner_sobolev_shear_eq_re_inner_comm`'s shape (`fun j k eta => dtSymbol t k eta j * g k eta` at
  `g := c alpha`), so `eq:P15a-exact-cancel` applies to it verbatim; the second is a lower-moment
  shear with no derivative on the data, hence bounded by the product estimate with nothing lost.

## Mathematical role

The three terms of `unreg_diff_hasDerivAt`'s right-hand side split into four after
`shearDot_dtMoment_split`, and the split is **forced by the mathematics**, not by convenience: the
top-order piece carries a derivative on the difference `h` and can only be handled by the exact
cancellation `eq:P15a-exact-cancel` (that derivative loss *is* `MATH-P15-cauchy-derivloss`), while
the lower-moment piece carries no derivative and is handled by the product estimate. The source's
`rem:P15a-vbeta-Jeps` describes exactly this asymmetry ("one lower moment, no extra derivative") and
defers the split; here it is carried out.

`sobolevNormQ_dtMoment_le` is why the uniqueness class carries **one Sobolev order above `q_0`**: the
product estimate `shearDot_vector_sobolevNormQ_le` measures its data factor in `H^{q_0}`, and the
data factor of the `D_t`-of-background term is a moment bracket, so a bracket must be paid for out of
the family's regularity. That order is spent here, once.

## Downstream users

Blueprint items 43-46 (P15a Layer H-D's assembly), landed in
`CauchyRepair/{UniqClass,UniqDerived,UniqData,LinPairing,Uniqueness,UniqWitness}.lean`:
`sobolevNormQ_dtMoment_le` prices group (ii)'s data factor, `sobolevNormQ_gradVCoeff_le` group (i)'s,
`sobolevNormQ_symbol_mul_le` the top-order transport shear's, and `shearDot_dtMoment_split` is what
makes the exact cancellation reach every multi-index.

## Compatibility notes

- **`weightedCoeffSq_symbol_mul_le` and `sobolevNormQ_symbol_mul_le` are the blueprint's item 49 at a
  general symbol.** That item is scoped to Layer H-E (`GATE-H3(B)`, the regularized half, deliberately
  out of scope for this packet) and stated at `mu := sepsDerivSymbol eps gamma`; the landed form is the
  same inequality with the symbol and the exponent free, because the unregularized half consumes it at
  `mu := dtSymbol` and `n = 1` instead. Landing it here does **not** discharge item 49's
  `GATE-F-bis` obligations, which are about *which* landed `sigma_eps`-derivative bound the
  regularized half cites.
- **The `!= top` conjunct is load-bearing, not decoration.** `sobolevNormQ` is a `toReal`, so a bound
  on it is vacuous on the infinite branch; `sobolevNormQ_add_le`, `l1L2Norm_le_sobolevNormQ` and
  `Pairing.lean`'s Cauchy–Schwarz all consume finiteness. This is exactly the gap
  `CauchyRepair/Product.lean`'s own page flags — "items 23-24 do not assert `!= top` for their
  left-hand side. Layer H is where that becomes load-bearing" — and these two theorems are how this
  file avoids it. **The landed items 23/25/31/32 still do not assert it**, which is one of the two
  things blueprint item 43 lacks.
- **`sobolevNormQ_dtMoment_le` is not a blueprint item.** The blueprint's Layer H-D lists no bound on
  the moment bracket, but item 43's group (ii) needs one — the data factor of
  `shearDot t E (dtMoment t (U.a t) alpha)` is exactly this bracket, and item 31 measures it in
  `H^{q_0}` and in `l^1_k L^2_eta`. It is written here so that the missing dependency is named rather
  than absorbed into a hypothesis of item 43.
- **The constant is `1 + |t|`, even in `t`**, matching the landed `norm_dtSymbol_le` and blueprint
  finding M1; no sign hypothesis on `t` appears anywhere in this file.
- **`shearDot_dtMoment_split`'s two summability hypotheses are needed for truth, not for the proof.**
  `shearDot` is a `tsum`, and a non-summable family makes both sides Mathlib's junk value `0`
  independently, so the identity would be an accident rather than a theorem. Same disclosure as
  `Limit/Profile/Algebra.lean`'s items 11-12 and `VectorProduct.lean`'s item 29.
- **Only `sobolevNormQ_dtMoment_le` and `shearDot_dtMoment_split` mention a Landau-damping object**
  (`dtMoment`, `dtMul`, `shearDot`), and even those mention no field, no potential and no profile.

## Deferred tasks

- `PROM-P15a-shear`: `measurable_dtSymbol_uncurry`, `aestronglyMeasurable_symbol_mul`,
  `weightedCoeffSq_symbol_mul_le` and `sobolevNormQ_symbol_mul_le` carry no Landau-damping object and
  belong in `AnalysisBase` beside the `Cylinder/Weighted/` layer. Not promoted in this packet.
- The consumer these exist for — blueprint item 43 (`unreg_lin_pairing_le`) — is not landed. No
  declaration here states any part of it.
