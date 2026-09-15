---
module_path: LandauDamping/Limit/Existence/Gevrey/Terms.lean
import_path: LandauDamping.Limit.Existence.Gevrey.Terms
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:reg-profile
    declaration: gevBound_regBg
    status: proved
    divergence: "The background term `F_eps[f_eps] . grad_v f^0` of the label, in the POINTWISE
      Gevrey envelope on the coefficient carrier rather than in `X_*`, and pointwise in one time
      `t` under the ABSOLUTE hypothesis `|t| <= T`. No base time enters. The field factor consumes
      Part A's polynomial envelope only."
  - label: eq:reg-profile
    declaration: gevBound_regQuad
    status: proved
    divergence: "The quadratic term `S_eps(F_eps[f_eps] . D_t S_eps f_eps)` of the label, in the
      pointwise Gevrey envelope on the coefficient carrier rather than in `X_*`, pointwise in one
      time under `|t| <= T`. Its right-hand side carries NO Gevrey input -- only Part A's
      polynomial envelope -- because the regularizer's own Gaussian manufactures the decay."
  - label: eq:reg-profile
    declaration: gevBound_regProfileRhsZero
    status: proved
    divergence: "The whole right-hand side of the label at the multi-index `alpha = 0`, term for
      term, in the pointwise Gevrey envelope on the coefficient carrier rather than in `X_*`, and
      pointwise in one time under `|t| <= T`. The equilibrium's velocity gradient enters as a
      Gevrey hypothesis `hg` rather than being derived, because its degree-one factor `eta_j` must
      be paid for; `gevBound_gradVCoeff` supplies it at a strictly smaller radius."
  - label: eq:reg-profile
    declaration: gevBound_regProfileRhs
    status: proved
    divergence: "The same statement at EVERY velocity moment `alpha`, with `regQuad` replaced by
      `Limit.regQuadMoment`. Same three narrowings as the `alpha = 0` form (pointwise on the
      coefficient carrier, one time under `|t| <= T`, the gradient's envelope as a hypothesis); no
      restriction on `alpha` is imposed here, the truncated range enters only through whoever
      supplies `hg`."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - gevrey
  - envelope
---

# `LandauDamping/Limit/Existence/Gevrey/Terms.lean`

P20b **Layer G2, part 2** — each of `eq:reg-profile`'s two terms carries a Gevrey envelope, and the
two are assembled into the vector field's. Blueprint items 46–49. The predicate and its algebra are
`Gevrey/Envelope.lean`; the scalar atoms are `Gevrey/Gain.lean`.

## Main definitions

- `gevShiftConst` — the shear's Gevrey shift constant `sum_{l in supp Pi_eps} <l, T.l>^s`. Defined
  as the landed `Limit.regModeWeight` at the Gevrey exponent, by reuse, so the two cannot drift.
- `shearEnvGevConst` — the shear's Gevrey envelope constant,
  `e^{lambda . gevShiftConst} . #(supp Pi_eps) . d`. Finite for exactly the reason
  `Limit.shearEnvConst` is.
- `gaussGevConst` — `e^{Gamma(lambda, s, mu)}`, the Gaussian-versus-Gevrey constant of item 39, at
  a general Gaussian coefficient `mu` so that both `mu = eps^2` (item 48) and `mu = eps^2/2`
  (item 49) are covered by one name.
- `gevSepsMomentEnv` — the Gevrey Leibniz constant of `Limit.sepsMoment`, the Gevrey twin of the
  landed `Limit.sepsMomentEnv`. Its symbol constant is `kappa_gamma . eps^{|gamma|}` rather than
  the `eps`-free `Sigma^{(|gamma|)}`, because the retained half-Gaussian is what pays here.

## Main theorems

- `gevShiftConst_def`, `gevShiftConst_nonneg`, `shearEnvGevConst_nonneg`, `gaussGevConst_pos`, `gaussGevConst_nonneg` — the constants' positivity lemmas.
- `mixedBracket_shear_rpow_le_of_abs_le` — one summand of `Limit.regModeWeight` is monotone in the
  horizon; the per-term form of the landed `Limit.regModeWeight_le_of_abs_le`.
- `gevBound_shear_shift` — **item 46**, the finite-mode-support mechanism and the only place
  `Pi_eps` is used in Part B: the Gevrey exponent splits additively at `k = l + (k-l)` and the
  field-leg factor is one term of a finite nonnegative sum.
- `gevBound_shearDot_of_support` — the shear against a Gevrey-bounded family, at the same radius;
  structurally the landed `Limit.envBound_shearDot_of_support` at the Gevrey weight.
- `gevBound_regBg` — **item 47**, `eq:reg-profile`'s background term at the Gevrey weight.
- `gevBound_Seps` — `S_eps` converts an order-`0` polynomial envelope into a Gevrey one. **The
  input is polynomial and the output is Gevrey**: the decay is manufactured by the regularizer.
- `gevBound_regQuad` — **item 48**, `eq:reg-profile`'s quadratic term at the Gevrey weight.
- `gevBound_gradVCoeff` — the equilibrium's velocity gradient at a strictly smaller radius: the
  Gevrey counterpart of the landed `Limit.envBound_gradVCoeff`, paying for the degree-one factor
  `eta_j` with the radius gap instead of with an extra bracket order.
- `gevBound_sepsMomentTerm`, `gevBound_sepsMoment` — the outer `S_eps` Leibniz sum at the Gevrey
  weight; where risk R-B1 is discharged.
- `gevBound_regQuadMoment` — the quadratic term at every velocity moment, the Gevrey twin of the
  landed `Limit.envBound_regQuadMoment`.
- `gevBound_neg_sub_aux` — the two-term combination `w||-z1 - z2|| <= K1 + K2`, stated abstractly
  for the heartbeat reason the landed `Limit.envBound_add_aux` records.
- `gevBound_regProfileRhsZero`, `gevBound_regProfileRhs` — **item 49**, the whole vector field at
  the Gevrey weight, at `alpha = 0` and at every `alpha`.

## Mathematical role

Three terms, three different sources of Gevrey decay, and **no fixed point**. The background term
gets its decay from the equilibrium (fixed data) through the finite-mode shear split; the quadratic
term gets it from the regularizer's own Gaussian; and in both cases the *solution* enters only
through Part A's polynomial envelope. That is why Part B needs no Gevrey contraction and no
smallness condition beyond Part A's, and it is also why nothing here survives `eps -> 0`.

## Risk R-B1, and why the budgeted fallback was not needed

The blueprint flagged that `Nonlinear.sepsDerivSymbol`'s bound
`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one` has already **spent** the Gaussian,
and budgeted a `gamma = 0` / `gamma != 0` split at a halved exponent as the fallback. The fallback
is not needed: the landed `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian`
already states `|d^gamma sigma_eps| <= kappa_gamma . eps^{|gamma|} . e^{-eps^2 <k,eta>^2 / 2}`,
with the Gaussian retained, at every `gamma` including `gamma = 0`. `gevBound_sepsMomentTerm`
consumes it directly, uniformly in `gamma`.

## Interval and regime

Every `d`, every `eps > 0`, every Gevrey radius `lam >= 0`. The exponent is `0 <= s <= 1` for the
shear items (46, 47), forced by `mixedBracket_rpow_add_le`, and `0 < s < 2` for the Gaussian items
(48, and 49's quadratic half), which is item 39's window; item 49 asks for `0 < s <= 1` and so
satisfies both. Time enters **only** through the absolute hypothesis `|t| <= T`, exactly as in
Layer I2 — **no base time appears in this module.**

## Downstream users

`Gevrey/Closure.lean` (Layer G3, blueprint items 50–51) and `Gevrey/Fields.lean` (Layer G4, items
52–56), neither of which exists yet.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `gevBound_regProfileRhsZero` and `gevBound_regProfileRhs` take the equilibrium gradient's Gevrey
  envelope as the hypothesis `hg` rather than reading it off `Limit.GevData`. That is forced: the
  gradient's degree-one factor cannot be paid at a fixed radius, so the supplier must choose the
  radius drop. `gevBound_gradVCoeff` is the intended supplier and Layer G3 is where the choice
  belongs.
