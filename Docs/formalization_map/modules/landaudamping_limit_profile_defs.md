---
module_path: LandauDamping/Limit/Profile/Defs.lean
import_path: LandauDamping.Limit.Profile.Defs
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: def:P15-eqn
    declaration: regQuad
    status: proved
  - label: def:P15-eqn
    declaration: regBg
    status: proved
  - label: eq:P08-NLfourier
    declaration: regQuad_apply
    status: proved
    source: p08-energy-nonlinear-commutator
  - label: eq:P07-leibniz
    declaration: iteratedCoordDerivX_coord_mul_complex
    status: partial
    source: p07-energy-linear-background
    divergence: "A `ContDiff R inf` hypothesis is carried, as on the landed
      `leibniz_iteratedCoordDerivX_coord_smul` this restates at `F = C`, and for the same reason:
      `iteratedCoordDerivX` is a total junk-tolerant definition whose value off the
      differentiability set is zero, so the identity is false without smoothness, while the source
      states the display inside a proof where `ass:P07-f0`(F0a) supplies it. The restatement is not
      decoration -- the landed lemma is proved for a general normed space, so at `F = C` its scalar
      action is the `NormedSpace R C` one rather than `C`'s own multiplication, and `rw` cannot see
      through the difference."
  - label: eq:P07-leibniz
    declaration: iteratedCoordDerivX_dtSymbol_mul
    status: partial
    source: p07-energy-linear-background
    divergence: "A standing `ContDiff R inf` hypothesis on the `alpha = 0` velocity fibre is added,
      which `eq:P07-leibniz` does not state, because `iteratedCoordDerivX` is total and the identity
      is false without it. The blueprint states this item with `deps:[]` and no analytic hypothesis;
      the hypothesis is standing data throughout this development (the `S3RegX` bundle's content)
      and is the same one the landed `isVelocityMomentFamily_shearDot` carries under the same name."
  - label: eq:P07-leibniz
    declaration: iteratedCoordDerivX_gradV
    status: partial
    source: p07-energy-linear-background
    divergence: "Same added `ContDiff R inf` hypothesis on the `alpha = 0` velocity fibre as
      `iteratedCoordDerivX_dtSymbol_mul`, and for the same reason: `iteratedCoordDerivX` is total,
      so the Leibniz identity at the linear factor `eta_j` is false without smoothness."
  - label: lem:P10-bg-symbol
    declaration: shearDot_of_homogeneous
    status: proved
    source: p10-density-volterra-reduction
tags:
  - landau-damping
  - p10
  - p15
  - profile-equation
  - fourier
---

# `LandauDamping/Limit/Profile/Defs.lean`

P10 Layer A: the operators `eq:reg-profile` is built from, on the coefficient carrier
`FieldTrace.MixedCoeffField d d` — the streaming multiplier, the coefficient-side equilibrium
gradient, the equation's two composite terms, and the collapse that spatial homogeneity of `f^0`
buys.

## Main definitions

- `dtMul` — `D_t = grad_v - t grad_z` on the coefficient carrier: multiplication by
  `Nonlinear.dtSymbol` componentwise. The repository had the symbol and its shear invariance but
  **no name for the operator**, which is why `eq:reg-profile` could not be written down.
- `gradVCoeff` — `(grad_v f^0)^_alpha`, the velocity gradient of the equilibrium on the coefficient
  carrier: `i eta_j f^0_alpha + alpha_j f^0_{alpha - e_j}`. The **first** coefficient-side
  realization of `grad_v f^0` in this repository.
- `regQuad` — `eq:reg-profile`'s quadratic term `S_eps(F_eps[b] . D_t S_eps b)`, both regularizers
  in the two positions the source puts them.
- `regBg` — `eq:reg-profile`'s background term `F_eps[b] . g`, named separately because it behaves
  differently under `d_eta^alpha` and has a different trace.

## Main theorems

- `iteratedCoordDerivX_add_fun`, `iteratedCoordDerivX_complex_const_mul`, `iteratedCoordDerivX_coord_mul_complex` — three calculus helpers about `iteratedCoordDerivX` alone: additivity in the function, a complex constant passing through, and `eq:P07-leibniz` in `C` with the real scalar action spelled as multiplication.
- `dtMul_apply`, `gradVCoeff_apply`, `regBg_apply` — the unfolding lemmas.
- `iteratedCoordDerivX_dtSymbol_mul` — `eq:P07-leibniz` at the **affine** factor `i(eta - t k)_j`:
  one surviving remainder, coefficient a bare `alpha_j` with no factor of `i`.
- `iteratedCoordDerivX_gradV` — `gradVCoeff f^0 alpha j` *is* the `alpha`-th velocity moment of
  `(grad_v f^0)_j`.
- `regQuad_apply` — the displayed form of the quadratic term, `eq:P08-NLfourier` transcribed from
  `srcCoeffIntegral` to `MixedCoeffField`, with `D_t`'s symbol at the **outer** frequency.
- `shearDot_of_homogeneous` — `lem:P10-bg-symbol`: a zero-mode-supported second factor collapses the
  shear sum to the single term `l = k`. No summability hypothesis.

## Mathematical role

`MATH-P10-regprofile` records that `eq:reg-profile` had no concrete Lean realization here. Two
objects were missing and everything else was landed: a **name** for `D_t` on the coefficient
carrier, and the coefficient-side `grad_v f^0`. This module supplies both and assembles the
equation's two terms; `Profile/Solution.lean` turns them into a solution concept.

`shearDot_of_homogeneous` is the item that turns P10 Layer D Step 3 from an assumed display into a
computation: `grad_v f^0` is spatially homogeneous, so its coefficient field lives on `k = 0`, so
the shear sum has exactly one surviving term — which is why the source's `J_eps Phi` display carries
a bare `E_eps(tau,k)` with no `l`-sum.

## Downstream users

Every other module of `Limit/Profile/`. `Profile/Moments.lean` and `Profile/QuadMoment.lean` consume
`dtMul` and `iteratedCoordDerivX_dtSymbol_mul`; `Profile/Solution.lean` consumes `regBg`, `regQuad`
and `gradVCoeff`; `Profile/Mild.lean` consumes `shearDot_of_homogeneous` and `regQuad_apply`.

## Compatibility notes

- **Two `Complex.I` conventions are fixed here and never revisited.**
  `Nonlinear.dtSymbol t k eta j = i(eta - t k)_j` and `FieldTrace.fieldCoeff` carries
  `-i k_j W(k)`. Their product is the source's `+k.(xi - k tau)` (`eq:P10-two-i`). Neither sign is
  simplified anywhere in `Limit/Profile/`; the single cancellation happens once, in
  `Profile/Mild.lean`'s trace items, and `Density.cdot_fieldSymbol_smul_I` had already done it once
  inside `bgTrace_eq_neg_Kflat_mul`.
- **Truncated `N` subtraction.** `alpha - Pi.single j 1` is `N`-truncated: at `alpha j = 0` it
  returns `alpha`, and the offending term dies by its own coefficient `(alpha j : C) = 0`, never by
  a case split. `Profile/Moments.lean`'s `dtMoment_zero` discharges it once.
- **The three calculus helpers are general-purpose** — they mention no Landau-damping object and are
  statements about `CoordSobolev.iteratedCoordDerivX` alone. They live here because this packet
  creates no `Base/` module (blueprint finding F6 removed the reason for one); register entry
  `PROM-P10-coordderiv-linear` records them as promotion candidates for
  `Base/CoordSobolev/`.
- `iteratedCoordDerivX_add_fun` and `iteratedCoordDerivX_coord_mul_complex` both cross the
  general-normed-space / `C`-specific instance seam that `AGENTS.md` records: `rw` reports
  "did not find an occurrence" on visibly identical terms, and `exact`/`calc`/`change` (which check
  defeq) succeed. Every proof in this module that touches the landed
  `leibniz_iteratedCoordDerivX_coord_smul` goes through one of those, deliberately.

## Deferred tasks

- The three calculus helpers are promotion candidates (`PROM-P10-coordderiv-linear`); not promoted
  in this packet, because `iteratedCoordDerivX` itself lives in this repository's `Base/`, not in
  `AnalysisBase`.
