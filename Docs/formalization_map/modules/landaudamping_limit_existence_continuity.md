---
module_path: LandauDamping/Limit/Existence/Continuity.lean
import_path: LandauDamping.Limit.Existence.Continuity
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-local
    declaration: continuousOn_regProfileRhsZero_time
    status: partial
    divergence: "One clause of the label's proof, isolated: `the map (t,f) |-> NL_eps(t,f) is
      continuous in t (the symbols depend continuously on t)`, which the source asserts in one
      parenthesis and which the Lean `HasDerivAt` route needs as a theorem. Proved at
      `alpha = 0`, along the iterate class on the window `[t0 - r, t0 + r]`, at a frozen frequency
      — not in `X_*`."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - continuity
---

# `LandauDamping/Limit/Existence/Continuity.lean`

P20 Layer D, blueprint item 23: **continuity of the Duhamel integrand**, in both variables.

`Limit.duhamelMapZero`'s integral is an `intervalIntegral`, so it takes Mathlib's junk value `0` at a
frequency where the integrand is not interval-integrable, and
`intervalIntegral.integral_hasDerivAt_right` — the only route to `heqn`'s `HasDerivAt` —
additionally needs the integrand continuous at the endpoint. This module supplies both, from the
class of `Limit/Existence/Class.lean` and nothing else.

## Two directions, two mechanisms

- **In the velocity frequency, at frozen time.** Everything is a finite sum (`Pi_eps`'s support) of
  products of continuous factors. No analysis, only bookkeeping.
- **In the time, at frozen frequency.** The time appears in *four* places — the field's datum `c_s`,
  the density trace's evaluation point `s.l`, the streaming symbol, and the shear's shifted argument
  `eta - s.l` — and the class's `hlip`/`hfib` pair handles all four through
  `Limit.RegIterZero.continuousOn_comp` and `Limit.continuousOn_fieldCoeff_time`.

## Main theorems

- `continuous_sepsSymbolC` — the Gaussian symbol is continuous in the velocity frequency.
- `continuous_dtSymbol_fibre`, `continuous_dtSymbol_time` — the streaming symbol, in each variable.
- `gradVCoeff_zero_apply` — the zeroth velocity gradient of the equilibrium, in the shape the
  continuity proofs use.
- `continuous_regBg_fibre`, `continuous_regQuad_fibre` — the two terms' velocity fibres are
  continuous.
- `continuous_regProfileRhsZero_fibre` — **the whole `alpha = 0` vector field has continuous
  velocity fibres.** This is what makes `RegProfileSolution.hmeas` reachable at the constructed
  solution.
- `continuousOn_regBg_time`, `continuousOn_regQuad_time` — the two terms are continuous in time
  along the class. `Nonlinear.dtSymbol_shift` keeps the streaming symbol out of the `l`-sum: at the
  shifted frequency it is the symbol at `(k, eta)`, independent of `l`.
- `continuousOn_regProfileRhsZero_time` — **the Duhamel integrand is continuous in time**, both
  terms assembled.

## Mathematical role

Blueprint item 23's two halves. With them the integrand is continuous on a compact interval, hence
interval-integrable, and continuous at each endpoint, which is exactly what
`intervalIntegral.integral_hasDerivAt_right` consumes.

## Downstream users

`Limit/Existence/Picard.lean`, `Limit/Existence/LocalExistence.lean`.

## Compatibility notes

- The coordinate projection is `EuclideanSpace.proj`, matching `Limit/CauchyRepair/Streaming.lean`'s
  usage rather than a hand-rolled `PiLp` bound.
- **P20a Part A base-time generalization, disclosed.** The three `continuousOn_*_time` lemmas moved
  from `[-T, T]` to the window `[t0 - r, t0 + r]` of `Limit.RegIterZero`. **No absolute-role
  hypothesis is needed by any of them** — verified: the proofs use only the class and continuity of
  `s |-> eta - s.l` — so this is a pure re-parameterization, recovered at `(t0, r) := (0, T)`, and
  no fidelity verdict changes.

## Deferred tasks

None of its own.
