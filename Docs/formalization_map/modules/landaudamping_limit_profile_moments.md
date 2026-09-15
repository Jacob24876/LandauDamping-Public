---
module_path: LandauDamping/Limit/Profile/Moments.lean
import_path: LandauDamping.Limit.Profile.Moments
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15-epsilon-limit-scattering
alignment:
  - label: lem:P15-reg-bounded
    declaration: euclidCoordDerivFamily_sepsSymbol_mul
    status: partial
    divergence: "What is formalized is the **Leibniz display inside** `lem:P15-reg-bounded`'s proof
      (`P15 tex :328-333`), `d_eta^alpha(sigma_eps phi) = sum_{beta<=alpha} C(alpha,beta)
      (d_eta^{alpha-beta} sigma_eps) d_eta^beta phi`, not the lemma's conclusion, which is the norm
      bound `E_t(S_eps h) <= C_S E_t(h)`. The display is reproduced with `sigma_eps` in the FIRST
      slot rather than the source's mirror form, so that the landed sum's own `Finset.Iic` guard
      governs the truncated subtraction and no reindex is performed; the two forms are the same sum.
      The uniform bound the proof then applies is separately landed as
      `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one` and is cited, not reproved."
  - label: lem:P00-Smap
    declaration: sepsMoment
    status: partial
    source: p00-reg-vp-gwp
    divergence: "The label names a **norm bound** on `X_*` (`|S_eps h|_{X_*} <= C |h|_{X_*}` and the
      same for `D_t S_eps h`); what is formalized is the Leibniz computation from its PROOF, carried
      to the coefficient carrier as an explicit velocity-moment family. No norm and no inequality
      appears anywhere in this module. Recorded because the blueprint's label table assigns
      `lem:P00-Smap` to these declarations, and a reader who resolves the label finds a statement
      this module does not prove."
  - label: lem:P00-Smap
    declaration: isVelocityMomentFamily_sepsMoment
    status: partial
    source: p00-reg-vp-gwp
    divergence: "Same label/statement mismatch as `sepsMoment`: the label's conclusion is a norm
      bound on `X_*`, while what is proved is that `S_eps` preserves the velocity-moment class with
      an EXPLICIT family, which is the coefficient-carrier content of the label's proof. A standing
      `ContDiff R inf` hypothesis on the `alpha = 0` velocity fibres is also carried, because
      `iteratedCoordDerivX` is total and the Leibniz rule's smoothness side condition is not
      derivable."
  - label: eq:P07-leibniz
    declaration: iteratedCoordDerivX_dtMul
    status: partial
    source: p07-energy-linear-background
    divergence: "`eq:P07-leibniz` restated at the named bracket `dtMoment`; it inherits
      `iteratedCoordDerivX_dtSymbol_mul`'s added standing `ContDiff R inf` hypothesis on the
      `alpha = 0` velocity fibre, which the source's display does not state because
      `iteratedCoordDerivX` is total."
tags:
  - landau-damping
  - p10
  - p15
  - gaussian-symbol
  - velocity-moments
---

# `LandauDamping/Limit/Profile/Moments.lean`

P10 Layers S and M: `lem:P00-Smap`'s Leibniz computation on the coefficient carrier — the `R -> C`
reading of the landed `sigma_eps` derivative calculus, the two-factor Leibniz assembly, and the
velocity-moment family of `S_eps b_0` written out.

## Main definitions

- `sepsMoment` — the velocity-moment family of `S_eps b_0`, written out:
  `sum_{gamma <= alpha} C(alpha,gamma) (-i)^{|gamma|} (d_eta^gamma sigma_eps) b_{alpha-gamma}`.
- `dtMoment` — the `alpha`-th velocity moment of `D_t c_0`, named once so that neither the
  regularized nor the unregularized side writes the bracket inline.

## Main theorems

- `euclidCoordDerivFamily_clm`, `euclidCoordDerivFamily_xToEuclidean`, `I_pow_add_mul_neg_I_pow`, `sum_sub_add_sum_of_le` — four calculus helpers: a continuous linear map commuting with
  `d_xi^beta` on the `l^2` carrier, the `X d` / `EuclideanSpace` bridge, the one sign the moment
  normalization creates (`i^{m+n} (-i)^n = i^m`), and `|alpha - gamma| + |gamma| = |alpha|` under
  the `Finset.Iic` guard.
- `contDiff_ofReal_sepsSymbol` — Layer `S1`: the complex-valued regularizer symbol is `C^inf` in
  `eta`. The landed `Nonlinear.differentiable_ofReal_sepsSymbol` is only `Differentiable`.
- `euclidCoordDerivFamily_ofReal_sepsSymbol` — Layer `S2`: `d_xi^beta` of the complex symbol is the
  inclusion of the landed real family `Nonlinear.sepsDerivSymbol`.
- `euclidCoordDerivFamily_sepsSymbol_mul` — Layer `M1`: the Leibniz display of `lem:P00-Smap`, on
  the same `l^2` carrier as the landed `sigma_eps` calculus, so **no transport is needed**.
- `sepsMoment_zero` — the `alpha = 0` collapse `sepsMoment eps b 0 = S_eps (b 0)`, and the place
  truncated `N` subtraction dies for the `Finset.Iic` index.
- `isVelocityMomentFamily_sepsMoment` — Layer `M3`: `S_eps` preserves the velocity-moment class,
  with an explicit family. This is the declaration the blueprint's slice 2, the never-filed
  `MATH-P10-regprofile-moments`, and P15a's flag `F1` were all pointing at.
- `dtMoment_apply`, `dtMoment_zero` — the unfolding lemma and the `alpha = 0` collapse
  `dtMoment t c 0 = dtMul t (c 0)`, which is where truncated `N` subtraction dies for the
  `alpha - e_j` bracket.
- `iteratedCoordDerivX_dtMul` — `dtMoment t c alpha j` *is* the `alpha`-th velocity moment of
  `(D_t c_0)_j`.

## Mathematical role

`eq:reg-profile` applies `S_eps` twice, and `S_eps` is the only operation in the equation that does
not commute with `d_eta^alpha` — the Gaussian symbol is differentiated too. `lem:P00-Smap`'s Leibniz
expansion repairs this, and with it in hand the regularized equation is explicit at **every**
multi-index rather than carrying the quadratic term's moment family as a binder. That is what
`GATE-A(c)` of the blueprint buys, and it is what `prop:P15-cauchy`'s `X_low` Grönwall was waiting
for.

## Downstream users

`Profile/QuadMoment.lean` (`regQuadMoment` is `sepsMoment` of a `shearDot` of a `dtMoment` of a
`sepsMoment`), `Profile/Solution.lean`, `Profile/Unreg.lean` (`dtMoment` and `dtMoment_zero`).

## Compatibility notes

- **The whole `sigma_eps` derivative calculus is cited, not rebuilt** — blueprint finding F6. It is
  landed under `Base/FieldTrace/FiberSobolev/SymbolDeriv/` (`PROM-P08-sigmaderiv`, closed
  2026-08-10, 34 declarations): `GaussianSymbol.euclidCoordDerivFamily_sepsSymbol` is the exact
  identity and is hypothesis-free, `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one` is
  the tex's `|d_eta^gamma sigma_eps| <= C_gamma` under `0 < eps` and nothing else — hence at exactly
  the tex's own regime, "for *every* `eps > 0`, not merely `eps <= eps_1`" — and
  `Nonlinear.sepsDerivSymbol` is already the named symbol family. What was genuinely absent is the
  `R -> C` reading (Layer S) and the assembly (Layer M).
- **`GATE-F(iii)` is the recorded convention**: the `eps`-free constant form
  `abs_euclidCoordDerivFamily_sepsSymbol_le_one` at `SigmaConst d |beta|` is what this development
  fixes as *the* `sigma_eps`-derivative bound. Layer M as scoped needs **no** bound at all —
  everything here is an identity — so the choice costs nothing now and fixes the convention for
  `prop:P15-cauchy` later.
- **The Leibniz index sits on the first factor, and must not be reindexed.** The landed
  `CoordSobolev.euclidCoordDerivFamily_mul` sums over `gamma in Finset.Iic beta` with `d^gamma` on
  the first factor and `beta - gamma` (truncated, but guarded by the `Iic` membership) on the
  second. The tex writes the mirror form; putting `sigma_eps` first is what makes the landed guard
  the one that governs the truncation. Reindexing to the mirror form would move the guard to the
  other index and the truncation would stop being harmless.
- **`(-Complex.I)^{|gamma|}` is created by the normalization, not chosen.** Dividing
  `d_eta^alpha(sigma_eps b_0)` by `i^{|alpha|}` leaves exactly `(-i)^{|gamma|}` on the `gamma`-th
  summand, because `i^{|alpha-gamma|}/i^{|alpha|} = i^{-|gamma|}`. `I_pow_add_mul_neg_I_pow` derives
  it rather than asserting it. It is **not** a `Complex.I` sign convention and must not be
  normalized against one.
- `Base/GevreySymbol/{HeatKernel,GaussAbsorption}.lean` are **not** reusable here: they carry the
  Gaussian's *integrals*, never a derivative of it, and their standing hypothesis shape
  `(0 <= mu) (0 < p) (p < 2)` excludes `sigma_eps`'s `(mu, p) = (-eps^2, 2)` twice over.
  `Base/GevreySymbol/WeightCoordDeriv.lean`'s weight-derivative bound is **analogous only**: it
  carries `p <= 1`, and at `p = 2` the bound it claims is false.

## Deferred tasks

- None. The two `lem:P00-Smap` rows are `partial` for a label/statement mismatch, not for missing
  content: the label's own conclusion is an `X_*` norm bound that belongs to P00's carrier and this
  packet contains no norm at all.
