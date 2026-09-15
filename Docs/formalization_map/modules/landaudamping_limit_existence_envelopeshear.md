---
module_path: LandauDamping/Limit/Existence/EnvelopeShear.lean
import_path: LandauDamping.Limit.Existence.EnvelopeShear
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-product
    declaration: envBound_shearDot_of_support
    status: partial
    divergence: "The coefficient-side counterpart in the pointwise envelope, not the label's
      `X_*` product estimate: the conclusion bounds `<k,eta>^{q0}||(E.u)(k,eta)||` by
      `Sigma_eps(q0,T) . M . S_u`, where `M` is a uniform bound on the field's coefficients and
      `S_u` the sheared family's envelope. The label's Gevrey norm on the coefficient factor is
      replaced by a plain sup bound, which is available only because `Pi_eps` makes the mode sum
      finite."
  - label: lem:P00-Smap
    declaration: envBound_Seps
    status: partial
    divergence: "The `S_eps` half of the label, in the pointwise envelope rather than in `X_*`, with
      the sharp constant `1` (the Gaussian symbol is bounded by `1`)."
  - label: lem:P00-Smap
    declaration: envBound_dtMul_Seps
    status: partial
    divergence: "The `D_t S_eps` half of the label, in the pointwise envelope rather than in `X_*`,
      with the explicit constant `(1+T) eps^{-1}`."
  - label: eq:reg-profile
    declaration: envBound_regBg
    status: partial
    divergence: "A closure estimate for the background term of the equation in the pointwise
      envelope; the label is the equation itself, not a bound."
  - label: eq:reg-profile
    declaration: envBound_regQuad
    status: partial
    divergence: "A closure estimate for the quadratic term of the equation in the pointwise
      envelope; the label is the equation itself, not a bound."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - envelope
---

# `LandauDamping/Limit/Existence/EnvelopeShear.lean`

P20 Layer D, part 2: **the envelope of `eq:reg-profile`'s vector field** — the ball half of blueprint
item 22's `henv` obligation.

Three mechanisms, and the first two are exactly the ones the blueprint identifies as unavailable at
`eps = 0`:

1. **`Pi_eps`'s finite mode support** turns the shear's lattice sum into a `Finset` sum, so the
   Peetre split `<k,eta> <= sqrt2 . <l,t.l> . <k-l,eta-t.l>` leaves behind a *finite* mode weight
   instead of requiring lattice decay.
2. **The Gaussian symbol pays for `D_t`.** The streaming multiplier costs one power of the bracket
   (the landed `Limit.norm_dtSymbol_le`); `Limit.bracket_mul_sepsSymbol_le` returns it at the price
   `eps^{-1}`. This is what makes `envBound_regQuad` close at the same order it consumes.
3. **The potential's decay is spent once**, on the field's own `|l|` prefactor.

## Main definitions

- `shearEnvConst` — `Sigma_eps(q0,T) = (sqrt2)^{q0} . Lambda_eps(q0,T) . d`, the shear's envelope
  constant at horizon `T`. Finite because `Pi_eps` has finite mode support.

## Main theorems

- `shearDot_eq_finsetSum_of_support` — a shear against a field supported in a `Finset` of modes is a
  `Finset` sum.
- `envBound_shear_term_le` — the Peetre split at one summand: the datum leg is absorbed by its own
  envelope and what remains sits at the *field's* mode only.
- `shearEnvConst_nonneg`, `shearEnvConst_le_of_abs_le` — positivity and horizon monotonicity.
- `envBound_shearDot_of_support` — the shear of a finitely supported field against an
  envelope-bounded family is envelope-bounded, **at the same order**.
- `envBound_Seps` — `S_eps` is an envelope contraction.
- `envBound_dtMul_Seps` — `D_t S_eps` is envelope-bounded at the same order, at the price
  `(1+T) eps^{-1}`. **The step with no `eps = 0` analogue.**
- `envBound_regBg` — the background term of `eq:reg-profile` is envelope-closed, linearly in each of
  its two factors.
- `envBound_regQuad` — the quadratic term is envelope-closed at the same order, **quadratically** in
  the datum's envelope. This is the pointwise counterpart of `Limit.xlowNorm_regQuadMoment_le`'s two
  facts.

## Mathematical role

The `X_low` analogue of this module is `Limit/ClosureTable.lean`. The two are independent: the
`X_low` table consumes `Limit.regField_modeSums_le` and hence the four `Jeps`-regularity slots; this
one consumes the envelope and nothing else.

## Downstream users

`Limit/Existence/EnvelopeLipschitz.lean`, `Limit/Existence/Rhs.lean`.

## Compatibility notes

- Every estimate is stated at a horizon `T` with `|t| <= T`, so that a single constant serves on the
  **two-sided** interval `[-T, T]`. `RegProfileSolution.heqn` asks for a two-sided derivative at
  `t = 0`, so a one-sided regime `0 <= t <= T` would not reach it.
- `envBound_shearDot_of_support` carries `0 <= S_u` explicitly rather than deriving it from the
  family's envelope, because at `d = 0` the index set `Fin d` is empty and nothing can be derived.

## Deferred tasks

None of its own; see `MATH-P20-envelope-not-xlow`.
