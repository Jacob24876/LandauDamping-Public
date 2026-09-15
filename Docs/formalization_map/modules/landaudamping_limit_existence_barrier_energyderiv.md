---
module_path: LandauDamping/Limit/Existence/Barrier/EnergyDeriv.lean
import_path: LandauDamping.Limit.Existence.Barrier.EnergyDeriv
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20
  - barrier
  - energy-identity
  - existence-theory
---

# `LandauDamping/Limit/Existence/Barrier/EnergyDeriv.lean`

P20 barrier, item 8: **the field-level `L^2` energy derivative under the Duhamel identity**.

The Duhamel identity gives a `HasDerivAt` at a single frozen frequency `(k, eta)`. The Grönwall of
items 9–11 needs the derivative of the whole squared `L^2` norm:

    d/ds ||w(s)||^2_{L^2}  |_{s=t}  =  2 Re <w(t), R_eps[f0](t, w(t))> .

Bridging the two is the interchange of `d/ds` with `sum_k int d_eta`, and that interchange is **not**
rebuilt here. `Limit.sq_sobolevNormQ_hasDerivAt` (`Limit/CauchyRepair/Energy.lean`, P15a Layer H-C
item 36) is the general engine at an arbitrary real Sobolev order; everything in this module is its
specialization to `q = 0`, plus the discharge of every one of its side conditions — and in
particular of the one side condition nothing in the repository could supply.

## Main definitions

- `energyDomConst` — the constant `2 S C_lin(S)` of the dominating function, with `C_lin` item 4's
  `Limit.rhsEnvConstLin` evaluated at item 1's low-norm budget `N = sqrt(K(d,q0)) S`. Never
  evaluated; only its nonnegativity is read.
- `energyDomFun` — **the dominating function itself**, `G(k,eta) = 2 S C_lin(S) <k,eta>^{-2q0}`. It
  is a function of the frequency alone: no time, no solution.

## Main theorems

- `sobolevWeight_zero_apply_eq_one`, `sobolevWeight_zero_eq_one_weight` — order `0` collapses the
  Sobolev weight to `1`, pointwise and as an equality of weights.
- `weightedCoeffSq_sobolevWeight_zero` — hence the weighted coefficient square at order `0` **is**
  `FieldTrace.mixedCoeffSquare`, unconditionally (junk values included).
- `sobolevNormQ_zero_eq_mixedL2Norm` — hence `Limit.sobolevNormQ 0` **is**
  `FieldTrace.mixedL2Norm`. This is the blueprint §2 table's entry "equivalently
  `Limit.sobolevNormQ 0`", discharged rather than asserted.
- `integrable_mixedBracket_rpow_neg_coeffMeasure` — the majorant profile `<k,eta>^{-2q0}` is
  integrable against `coeffMeasure d d = count (x) volume`, with value `Limit.bracketMass d q0`,
  exactly for `d < q0`. This assembles item 1's two separate halves (fibre integrability, mode
  summability) into the single product-measure statement Mathlib's dominated differentiation wants.
- `abs_energyDeriv_zero_le` — **the pointwise majorant**: if `h s` and `F` carry envelopes `S` and
  `C` at the same order `q0`, then `|energyDeriv 0 h F s k eta| <= 2 S C <k,eta>^{-2q0}`.
- `energyDomConst_nonneg`, `integrable_energyDomFun` — the named constant's positivity lemma, and
  the integrability of the dominating function.
- `sq_mixedL2Norm_hasDerivAt_of_duhamel` — **item 8**: for a `w` that on an open window carries
  fibre continuity, a uniform envelope `EnvBound q0 S`, and the pointwise `HasDerivAt` the Duhamel
  identity produces, the squared `L^2` norm is differentiable at the centre with derivative
  `2 Re <w(t), R_eps[f0](t, w(t))>`.

## Mathematical role

`Limit.sq_sobolevNormQ_hasDerivAt` has exactly one hypothesis that no landed statement discharges:
an **integrable dominating function** for the frequency-wise energy derivative
`Limit.energyDeriv` on a neighbourhood of `t`. Constructing it is this module's whole content. The
envelope class is what makes it constructible — only a `(k, eta)`-uniform pointwise majorant gives a
`G` that is independent of the solution's time — and the two factors of the energy derivative are
majorized by two landed envelopes at the **same** order `q0`: item 1's `EnvBound.norm_le_rpow_neg`
for the solution, and item 4's `envBound_regProfileRhsZero_of_mixedL2` for the vector field, whose
own low-norm budget is again item 1's conclusion. Their product decays like `<k,eta>^{-2q0}`, which
is precisely item 1's convergence integrand.

## Compatibility notes

- **`MATH-P15a-uniqueness-assembly` residual (b) is NARROWED, not closed, and the entry is restated
  in the same commit.** That residual reads: `GATE-H1`'s energy input "is *proved* by the landed
  `Limit.sq_sobolevNormQ_hasDerivAt` at the cost of one integrable dominating function for the
  frequency-wise energy derivative, and **the assembly does not construct that function**; it
  discharges the hypothesis only at the stationary family, where it is `hasDerivAt_const`."
  `energyDomFun` **is** that function, and `sq_mixedL2Norm_hasDerivAt_of_duhamel` consumes it at a
  genuinely time-dependent curve — every solution of the Duhamel identity on the window. What is
  *not* settled: the construction is at the **regularized** vector field `Limit.regProfileRhsZero`
  at `eps > 0` and at order `q = 0`, with the envelope class supplying the majorant, whereas
  `thm:P15a-uniqueness` needs the same input at the **unregularized** profile equation at order
  `q0` for a family controlled in `X_low`. `Limit.unreg_cauchy_stability`'s `henergy` slot is still
  a hypothesis, and residual (c)'s stationary witness is untouched. This is the same shape as item
  7's narrowing of residual (a).
- **The `q0` threshold is the blueprint's `q0 > d`, and it was measured, not copied.** Item 7's
  precedent required this be checked: there the predicted `q0 > d` was actually `q0 > 2d + 1`,
  because `D_t`'s streaming symbol spends one power of the bracket that the envelope's order has
  already paid for, and the missing power had to be bought from the Gaussian regularizer
  (`Limit.bracket_mul_sepsSymbol_le_rpow_neg`). It does **not** recur here: `D_t` sits inside
  `Limit.regQuad`, whose bracket cost `Limit.envBound_dtMul_Seps` already discharges *inside* item
  4's constant, so item 4 concludes an envelope at the plain order `q0` and the two factors decay
  symmetrically. Checked by elaborating the two landed signatures against each other before the
  proof was written.
- **The truncation is an implementation device, not a hypothesis.**
  `Limit.sq_sobolevNormQ_hasDerivAt` asks for product-measure measurability at **every** real time,
  while the barrier's quantified `w` carries GATE C(C-i)'s fibre continuity only on its window. The
  engine is therefore applied to `h s = if s in (t-r, t+r) then w s else 0` and the conclusion
  transported back by `HasDerivAt.congr_of_eventuallyEq`, the window being open. Nothing is added to
  item 8's statement, and doing it once here keeps items 9–11 free of it.
- **`sobolevWeight_zero_eq_one_weight` is deliberately not named `sobolevWeight_zero_eq_one`.** That
  name is already taken in this namespace by `Limit/Scattering.lean`, which proves the identical
  fact for the scattering layer; the collision was found by the elaborator. This module sits far
  below `Scattering.lean` in the import order, so the two-line fact is re-proved rather than an
  unrelated layer being pulled into the barrier's import closure.
- No `alignment:` rows: the source performs this differentiation in one sentence inside
  `prop:P00-continuation`'s proof and gives it no label, so item 8 carries no `label:` in the
  blueprint and its `faithfulness:` is `exact`. `source:` is set because the module exists to
  realize that step of `prop:P00-continuation` on this carrier.

## Downstream users

Blueprint items 9–11 — `eq:P00-L2-growth` (the low-norm Grönwall, which pairs this derivative with
item 7's exact cancellation), `eq:P00-continuation` and the packet headline. Not yet landed.

## Deferred tasks

- `MATH-P15a-uniqueness-assembly` — residual (b) narrowed here (regularized field, order `0`);
  residuals (a)'s unregularized half and (c)'s stationary witness are untouched.
- `MATH-P20-barrier-q0-threshold` — this module **binds** it: `d < q0` is a hypothesis of
  `integrable_mixedBracket_rpow_neg_coeffMeasure`, of `integrable_energyDomFun` and of item 8
  itself, and the landed consumers' `hq0 : 0 <= q0` does not imply it.
- `MATH-P09-frozen` — the same analytic fact at the Gevrey weight is still owed; this module is at
  the Sobolev weight and at order `0` only.
