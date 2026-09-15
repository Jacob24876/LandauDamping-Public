---
module_path: LandauDamping/Limit/FieldApplications.lean
import_path: LandauDamping.Limit.FieldApplications
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:P15-field-concl
    declaration: barePullbackField_WNinf_le
    status: partial
    divergence: "`lem:P15-field` assembled from Steps 1-3 and Step 4. It inherits
      `bareFieldCoeff_mode_sum_le`'s divergences (the moment reading of Step 2, the parametrized
      moment order, the sharp finiteness condition) and `fieldSumConst`'s (the derived exponent
      and the explicit `2^{gamma_W/2}`); the constant additionally carries this repository's
      `fourierMode` normalization `(2 pi)^{-d/2}`, which the source's display suppresses."
  - label: cor:P15-field-appl
    declaration: pullbackField_WNinf_le_uniform
    status: partial
    divergence: "clause (a) of the corollary, stated for an arbitrary regularization parameter
      and an arbitrary datum rather than at `J_eps f_eps(t)` specifically, so that it composes
      with `eq:P15-uniform` at any bound `M` on the joint Sobolev norm. The velocity-moment family
      of the regularized datum is a hypothesis (`ha0`, `hvel`) rather than constructed: the exact
      commutation of `Pi_eps` and `Theta_eps *` with `partial_eta^alpha`, which makes that family
      `alpha |-> J^flat_eps (v^alpha b)^`, is not proved here."
  - label: cor:P15-field-appl
    declaration: pullbackField_sub_regularizers
    status: partial
    divergence: "clause (b)'s first step -- the identity `F_eps[b] - F_{eps'}[b] =
      F[(J_eps - J_{eps'})b]` -- rather than the estimate that follows from it; the estimate is
      `barePullbackField_WNinf_le` applied to that difference, at `P := p_mid`. Both mode families
      are assumed summable, which is what licenses splitting the lattice series."
tags:
  - landau-damping
  - p15
  - fourier
---

# `LandauDamping/Limit/FieldApplications.lean`

`lem:P15-field` assembled, and the two applications `cor:P15-field-appl` makes of it.

## Main definitions

None.

## Main theorems

- `barePullbackField_WNinf_le` — **`eq:P15-field-concl`**: Steps 1–3 and Step 4 composed.
- `pullbackField_WNinf_le_uniform` — `cor:P15-field-appl`(a), the regularized datum, through the
  `rfl` bridge `pullbackField ε W b t = barePullbackField W (J_ε b) t`.
- `bareFieldCoeff_sub` — the field symbol is subtractive in the datum, pointwise and hypothesis-free.
- `barePullbackField_sub` — linearity of `u ↦ 𝓕[u]`, the first step of `cor:P15-field-appl`(b).
- `pullbackField_sub_regularizers` — `cor:P15-field-appl`(b)'s identity
  `𝓕_ε[b] − 𝓕_{ε'}[b] = 𝓕[(J_ε − J_{ε'})b]`.

## Mathematical role

The whole point of `lem:P15-field` is a constant that mentions **no `ε` and no horizon `T`**:
`fieldSumConst d q N P C_W γ_W` is a closed expression in those six arguments alone. The only
`t`-dependence in the conclusion is the explicit free-transport chain-rule factor `(1+t)^N`. That
is what `lem:P00-field-bound`'s `C_{ε,N,T}` — built from the Gaussian regularizer's normalizing
constant `M_ε ∼ ε^{-d/2}` — cannot give, and it is why the packet's central lemma exists.

The two applications are compositions rather than re-derivations, because `LandauDamping/Limit/
BareField.lean` makes the regularizer-stripping a `rfl`.

## Downstream users

`prop:P15-cauchy` (not formalized — register entries `MATH-P15-cauchy-derivloss` and
`MATH-P10-regprofile`) and the scattering layer, which reruns Steps 1–3 without absorbing the
density factor.

## Compatibility notes

The velocity-moment family of a regularized datum is a hypothesis here, not a construction: for
the repaired `J^♭_ε = M_{ϑ_ε}Π_ε` it is `α ↦ J^♭_ε (v^α b)^`, because `Π_ε` depends on `k` only
and `Θ_ε ∗` is a convolution in `η`, so both commute exactly with `∂_η^α` — but that commutation
(differentiation under the convolution integral) is not proved in this repository.

## Deferred tasks

The exact commutation just described is unproved; every consumer therefore carries the regularized
datum's moment family as data plus its naming equation, which is what `GlobalData` supplies for
the unregularized datum. This is bookkeeping rather than mathematics, but it is not free.
