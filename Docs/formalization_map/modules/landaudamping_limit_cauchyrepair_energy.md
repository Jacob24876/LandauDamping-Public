---
module_path: LandauDamping/Limit/CauchyRepair/Energy.lean
import_path: LandauDamping.Limit.CauchyRepair.Energy
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
tags:
  - landau-damping
  - p15a
  - energy-identity
  - gronwall
  - dominated-differentiation
---

# `LandauDamping/Limit/CauchyRepair/Energy.lean`

P15a Layer H-C: the step from the **pointwise** time derivative of a coefficient field at a frozen
frequency `(k, eta)` to the derivative of the **field-level** squared `X_low` norm the Grönwall runs
on, and the Grönwall engine itself. This is the packet's one genuine analytic gap, and it is
**proved** here rather than assumed (blueprint `GATE-H1(beta)`).

## Main definitions

- `energyDeriv` — the frequency-wise energy derivative `2 W(k,eta)^2 Re(conj(h(s,k,eta)) F(k,eta))`,
  i.e. the pointwise derivative of `s |-> (W(k,eta) |h(s,k,eta)|)^2` when `d_s h = F`. Named so that
  the integrable-domination hypothesis of `sq_sobolevNormQ_hasDerivAt` has something to be stated
  against.
- `sqXlow` — the **squared** `X_low` functional `sum_{|alpha| <= floor m} ||<grad>^{q_0}(v^alpha h)||^2_{L^2}`.
  This, not `xlowNorm ^ 2`, is what the Grönwall runs on, because it is the quantity whose time
  derivative is a sum of pairings.
- `cauchyGronRate` — the Grönwall rate `2 #{alpha : |alpha| <= floor m} C + 1`. The `+1` is the Young
  absorption of the forcing term, and it is what makes the differential inequality **linear** in
  `sqXlow`, hence closable by Mathlib.

## Main theorems

- `weightedCoeffSq_toReal_eq_integral_sqNorm` — item 35, the `lintegral`-to-Bochner bridge:
  `(M_W(a)).toReal = int (W(k,eta)|a_k(eta)|)^2 d(count (x) volume)`. This is what makes
  `weightedCoeffSq` visible to Mathlib's differentiation-under-the-integral theorem at all — a `tsum`
  of lower Lebesgue integrals on the left, a single Bochner integral on one measure space on the
  right. **Unconditional**: no finiteness hypothesis (see Compatibility notes).
- `energyDeriv_apply` — unfolding (`rfl`).
- `sq_sobolevNormQ_hasDerivAt` — item 36, **`GATE-H1(beta)`, the pointwise-to-field-level energy
  identity**: `d/ds ||h(s)||^2_{H^q}|_{s=t} = 2 Re <<<grad>^q h(t), <grad>^q F>>`, with `F = d_s h(t)`
  in the pointwise sense and `<<.,.>>` the `coeffPairing` of `CauchyRepair/Pairing.lean`. Route: item
  35 turns the left-hand side into a Bochner integral against `coeffMeasure d d`; Mathlib's
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` differentiates it there, its
  pointwise-derivative slot discharged by `AnalysisBase.AbstractODE.normSq_hasDerivAt` at
  `k = C`, `H = C` — the frozen fibre *is* a curve in `C`, and this is the only legitimate use of
  that lemma in the packet; the limit is the pairing by item 35 again, `Complex.reCLM` crossing the
  integral by `ContinuousLinearMap.integral_comp_comm`.
- `sq_xlowNorm_hasDerivAt` — item 37, the same identity at every multi-index, summed:
  `HasDerivAt.sum` over `multiIndexLeDeg d (floor m)`. Nothing analytic happens here, the
  `alpha`-sum being finite.
- `sqXlow_def`, `sqXlow_nonneg` — unfolding and positivity.
- `sqXlow_le_sq_xlowNorm` — one half of convention (i)'s gap: a sum of squares is at most the square
  of the sum, the summands being nonnegative. No card factor in this direction.
- `xlowNorm_le_card_mul_sqXlow` — the other half, and **the only place in this packet where that gap
  is crossed**: `||h||_{X_low} <= sqrt(#{alpha}) sqrt(sqXlow h)`, finite-dimensional Cauchy–Schwarz
  (`sq_sum_le_card_mul_sum_sq`) between the constant vector `1` and the vector of norms.
- `cauchyGronRate_def`, `cauchyGronRate_pos` — unfolding and positivity.
- `sqXlow_le_gronwallBound` — item 39, **the Grönwall engine**. From
  `S'(t) <= 2||h(t)||_{X_low}(C||h(t)||_{X_low} + R)` on `[0,T]` it concludes
  `S(t) <= gronwallBound (S 0) (2 N_alpha C + 1) (N_alpha R^2) t`. Route:
  `xlowNorm_le_card_mul_sqXlow` turns the right-hand side into `2 N_alpha C S + 2 sqrt(N_alpha S) R`;
  the Young absorption `2 sqrt(N_alpha S) R <= S + N_alpha R^2` at `eps = 1` makes it linear, and
  Mathlib's `le_gronwallBound_of_liminf_deriv_right_le` closes it — the same shape
  `RegularizedVP/EnergyEstimates.lean` already uses in this repository.
- `aestronglyMeasurable_weight_mul_norm_sq`, `memLp_sobolevMulCoeff` — `private`, the two
  product-measure measurability/`MemLp` steps every Bochner integral in this file consumes.

## Mathematical role

The source performs this step in one sentence ("multiply by `<grad>^{q_0}` and pair against
`<grad>^{q_0}w`"), and the blueprint's superseded item 30 got it wrong: it cited
`AnalysisBase.AbstractODE.normSq_hasDerivAt`, which needs an `L^2`-valued curve and does **not**
apply to a pointwise family. Every `HasDerivAt` in `Limit/Profile/` is pointwise in `(k, eta)` —
`UnregProfileSolution.heqn`, `unreg_diff_hasDerivAt`, `RegProfileSolution.heqn`, `diff_hasDerivAt` —
deliberately, because the shifted arguments `eta - t l` of a shear are null sets for an `L^p`-based
coefficient (`Nonlinear.IsDtCoeff`'s docstring). So the missing step is differentiation under
`sum'_k int d eta`, which is the analytic fact `MATH-P09-frozen` names, and this file is its first
proof anywhere in the project. `MATH-P15a-energy-fieldlevel` closes here.

The Grönwall half is the mechanism `eq:P15-cauchy-concl` runs on, and item 38 is the single place
`Limit/Classes.lean`'s convention (i) (`xlowNorm` is a sum of norms, the source's `X_low` a
root-sum-of-squares) is traded for the square the Grönwall needs.

## Downstream users

Blueprint items 43-46 (`unreg_lin_pairing_le`, `unreg_cauchy_stability`, `unreg_uniqueness`,
`unregClass_of_zeroMode`) — P15a Layer H-D, **not landed**; see register entry
`MATH-P15a-uniqueness-assembly` for what they still lack. `sq_xlowNorm_hasDerivAt` and
`sqXlow_le_gronwallBound` are stated in exactly the shape those items consume, so the assembly is a
citation of this file rather than a re-derivation.

## Compatibility notes

- **Two divergences from the blueprint's displayed signature for item 35, both disclosed.** (a) The
  blueprint states the measurability hypothesis fibrewise
  (`forall k, AEStronglyMeasurable (a k) volume`); the landed form is
  `AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d)`, which is what
  `weightedCoeffSq_eq_lintegral` consumes and what every landed `Limit/` carrier states — no
  fibrewise-to-product bridge for `count (x) volume` exists in either repository (register entry
  `MATH-coeffmeasure-fibrewise`); the same change of shape is already recorded on `Pairing.lean` and
  `VectorProduct.lean`. (b) The blueprint's finiteness hypothesis `hfin` is **dropped**, the identity
  being unconditional: `integral_eq_lintegral_of_nonneg_ae` needs no integrability, and on the
  infinite branch both sides are `0`. Dropping it is load-bearing downstream —
  `sq_sobolevNormQ_hasDerivAt` needs the identity at **every** time near `t` and carries finiteness
  at `t` only.
- **Two divergences from the blueprint's displayed signature for item 36, both disclosed.** (a) The
  blueprint's `hpt` binder is redundant with `hderiv` and is dropped, as the blueprint itself
  instructs. (b) The blueprint carries `hderiv` at `t` only plus an `hlocderiv` naming the derivative
  of the weighted square at every nearby `s` as `energyDeriv q h F s k eta` — with the derivative `F`
  **frozen at `t`**. That is false for any `h` which is not affine in time, and would make the
  hypothesis unsatisfiable for the intended consumer. The landed form asks instead for a **local
  derivative family** `Fs` with `Fs t = F`, differentiating `h` on the whole interval, which is
  exactly what `unreg_diff_hasDerivAt` supplies at every time, and *derives* the weighted-square
  derivative from it by `normSq_hasDerivAt` at `H = C`. This is a repair of the hypothesis, not a
  weakening of the conclusion.
- **The dominating function is the honest price of `GATE-H1(beta)`, and it is not the conclusion in
  disguise.** `hG`/`hdom` ask for an integrable majorant of the frequency-wise energy derivative on
  a neighbourhood of `t`; that is the same species as the `hFubini`/`hint` hypotheses the landed
  `Limit/Profile/Mild.lean` and `Volterra.lean` already carry, and it discharges at `h == 0` with
  `G = 0`. `GATE-H1(alpha)` — the identity as a named license — was **not** taken, and
  `GATE-H1(gamma)` (the `L^2`-valued lift) is refused and recorded in the blueprint.
- **`sq_sobolevNormQ_hasDerivAt` carries finiteness of the derivative field too** (`hFfin`,
  `hFmeas`). It is needed twice: to put both Sobolev-rescaled fields in `L^2(coeffMeasure)` so that
  the pairing integrand is integrable (`MemLp.integrable_mul`), which is what lets `Complex.reCLM`
  cross the Bochner integral. Without it the displayed derivative would not be a convergent object.
- **`sqXlow` versus `xlowNorm^2` is a two-way inequality with a `#{alpha}` gap, and item 38 is the
  only place it may be crossed.** Crossing it twice in one chain silently squares the card factor.
  The gap exists *because* of `Limit/Classes.lean`'s convention (i), which is already recorded
  `partial` on that module's page and must not be "reconciled".
- **Item 39's `Sd` is an explicit function argument.** The blueprint's displayed signature writes
  `Sd t` with `Sd` undeclared; it is bound as `(Sd : ℝ → ℝ)`.
- **Nothing in this file mentions a field, a potential or a profile.** `energyDeriv`, `sqXlow`,
  `cauchyGronRate` and all six theorems are about coefficient fields, `coeffMeasure` and
  `multiIndexLeDeg` alone; only `LDParameters` enters, and only through the index cutoff `floor m`.

## Deferred tasks

- `PROM-P15a-shear`: `weightedCoeffSq_toReal_eq_integral_sqNorm`, `energyDeriv` and
  `sq_sobolevNormQ_hasDerivAt` carry no Landau-damping object and belong in `AnalysisBase` beside the
  `Cylinder/Weighted/` layer, with the two private helpers. Items 37-39 mention `LDParameters` only
  through `multiIndexLeDeg d (floor P.m)` and would promote with a `Finset` argument in its place.
  Not promoted in this packet.
- A fibrewise-to-`coeffMeasure` measurability bridge is still missing from both repositories
  (`MATH-coeffmeasure-fibrewise`); it is what would let item 35 carry the blueprint's fibrewise
  hypothesis shape, and it is one of the two things blueprint item 43 needs.
- `MATH-P09-frozen` is **narrowed, not closed**, by this file: the `coeffMeasure`/Sobolev-weight
  instance is proved here, and what remains is the `Ener_eps`/Gevrey-weight instance the entry was
  filed for, which differs only in the weight — item 36 is the template.
