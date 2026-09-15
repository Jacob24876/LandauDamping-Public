---
module_path: LandauDamping/Limit/Existence/Barrier/ClosureLow.lean
import_path: LandauDamping.Limit.Existence.Barrier.ClosureLow
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-Y-ode
    declaration: rhsEnvConstLin
    status: partial
    divergence: "The label is the scalar differential inequality
      `Y' <= b(s) (S_{f0}/((1+T) eps^{-1}) + Y(s))` for the `X_*` norm; what is defined here is the
      envelope-closure constant that FEEDS it on this carrier -- an affine function
      `rhsLinForcing + rhsLinRate . S` of the datum's pointwise envelope `S`, whose rate
      `rhsLinRate` is the label's `b` with `N` in place of `mixedL2Norm (w s)`. The inequality
      itself is not stated here; only the closure estimate whose affineness in `S` is what makes it
      integrable."
tags:
  - landau-damping
  - p20
  - barrier
  - existence-theory
  - envelope
---

# `LandauDamping/Limit/Existence/Barrier/ClosureLow.lean`

P20 barrier, items 3–4: **the closure table with the field factor spent in the low norm**, and the
affine constant that results.

`Limit.envBound_regBg` and `Limit.envBound_regQuad` close the two terms of `eq:reg-profile` in the
pointwise envelope with the field factor in the **high** norm, so `Limit.rhsEnvConst` is
**quadratic** in the datum's envelope `S`. The blueprint's math-check measured the cost of that:
`Y' = A Y + D Y^2` blows up in finite time at `t* = A^{-1} log(1 + A/(D Y_0))`, so no Grönwall can
extract a barrier from the landed estimate.

This module re-runs the same closure at `M := C_fld . N`, with `N` an upper bound for
`||c||_{L^2}`. **No proof is re-run**: `Limit.envBound_shearDot_of_support` already takes its field
bound `M` as a free parameter, so both halves are the landed calls at a different `M`.

## Main definitions

- `rhsLinForcing` — `Sigma_eps(q0,T) C_fld N S_{f0}`, the part of the vector field's envelope
  constant that does not see the datum's own envelope. The forcing term of `eq:P00-Y-ode`.
- `rhsLinRate` — `Sigma_eps(q0,T) C_fld N (1+T) eps^{-1}`, the coefficient of the datum's envelope.
  This is the blueprint's `b(s)` with `N` in place of `mixedL2Norm (w s)`.
- `rhsEnvConstLin` — the assembled ball constant `rhsLinForcing + rhsLinRate . S`. **Affine in `S`
  by construction**, where `Limit.rhsEnvConst` is quadratic.

## Main theorems

- `envBound_regBg_of_mixedL2` — the background term closes at `Sigma_eps C_fld N S_g`. **No
  envelope on the datum is assumed at all**: the background term's entire dependence on the datum
  runs through the field factor, which is now bounded in `L^2`.
- `envBound_regQuad_of_mixedL2` — the quadratic term closes at
  `Sigma_eps C_fld N (1+T) eps^{-1} S`, i.e. **linearly** in the envelope. Exactly one of its two
  legs still spends the envelope, the streaming leg `D_t S_eps c`.
- `rhsEnvConstLin_def` — the affineness certificate, so that the Grönwall step can rewrite with the
  split rather than re-deriving it.
- `rhsLinForcing_nonneg`, `rhsLinRate_nonneg`, `rhsEnvConstLin_nonneg` — the positivity lemmas of
  the three named constants.
- `envBound_regProfileRhsZero_of_mixedL2` — item 4: the whole `alpha = 0` right-hand side closes at
  `rhsEnvConstLin`, by the triangle inequality on the two halves.

## Mathematical role

Affineness in `S` is the point. A quadratic differential inequality blows up at a finite time; an
affine one does not, so this is what lets the eventual Grönwall (blueprint item 10) close on every
horizon. The asymmetry that produces it — the field factor decoupled into the low norm, the
streaming factor still in the high one — is the same mechanism the blueprint identifies at every
velocity-moment order, where `Limit.regQuadMomentEnv`'s field factor sees the graded family only
through `b 0`.

## Downstream users

The energy and Grönwall layers of the barrier packet (blueprint items 8–11), not yet landed.

## Compatibility notes

- `envBound_regBg_of_mixedL2` deliberately does **not** take an `EnvBound` on the datum, although
  the blueprint's prose states both halves "under `EnvBound q0 S c`, `mixedL2Norm c <= N`". The
  background term does not need it, and dropping it is what keeps `rhsLinForcing` free of `S` —
  i.e. what makes `rhsEnvConstLin` affine rather than merely of lower degree.
- Every estimate is stated at a horizon `T` with `|t| <= T`, so one constant serves on the
  two-sided interval `[-T, T]`, matching `Limit/Existence/EnvelopeShear.lean`'s convention.
- The single `alignment:` row is a scope divergence, not a conditionality: the theorems here are
  unqualified closure estimates. The page is `production` accordingly.

## Deferred tasks

None of its own. The barrier this table feeds is `MATH-P20-apriori-barrier`, still open; the
threshold its `L^2` input runs at is `MATH-P20-barrier-q0-threshold`.
