---
module_path: LandauDamping/Limit/GlobalData/QuadEst.lean
import_path: LandauDamping.Limit.GlobalData.QuadEst
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - p22
  - global-data
  - licence
  - estimates
  - symbol
---

# `LandauDamping/Limit/GlobalData/QuadEst.lean`

P22 **Layer E part 6** — `Limit.QuadEstLicence` discharged at a Gevrey-bounded moment family.

## Main theorems

- `norm_symbMul_dtSymbol_le_bracket` — the transport rows' multiplier grows at most like the mixed
  bracket, at **every** `γ` (including `γ = 0`).
- `quadEstLicence_of_gevBound` — all fourteen fields of `Limit.QuadEstLicence`.

## Mathematical role

`Limit.QuadEstLicence` is the bundle under which `eq:P08-V`, `eq:P08-Sin`, `eq:P08-Sout` and hence
`Limit.sum_abs_re_pairing_regQuadMoment_le` (`eq:P08-main` at the true nonlinearity) are proved. Its
fourteen fields are of exactly three kinds:

* **two finiteness clauses** `hfin`, `hfinD` — the weighted coefficient square of the **raw**
  family at the energy and the dissipation Sobolev order, both
  `Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent`, whose order is a free parameter precisely
  so that the dissipation slot costs nothing extra. These are the only two fields of the bundle that
  read a Gevrey envelope on the raw family at all;
* **five `habs` clauses** — `habsC` is the landed `Limit.summable_norm_integral_comm_pairing`; the
  other four are `Limit.summable_norm_integral_gevreyMul_of_everyRadius` at the every-radius
  envelope of the corresponding shear;
* **four `hsp` clauses** — `Limit.PairingSplit` at those same shears, through
  `Limit.pairingSplit_gevreyMul_of_everyRadius`, i.e. the same envelopes plus fibrewise
  measurability of the multiplier.

## Downstream users

`Limit/GlobalData/QuadSolution.lean`.

## Compatibility notes

- **The transport rows are the one place a bound is not uniform, and `eq:P08-symbol-pays` cannot be
  used.** `π_γ·𝒟ₜ` has norm `≤ C(α,γ)Σ^{(|γ|)}(1+|t|)⟨k,η⟩` — it grows. The landed
  `Limit.norm_symbMul_dtSymbol_le` removes that growth only for `γ ≠ 0`, and
  `Limit.QuadEstLicence` quantifies over all of `Finset.Iic α`, `γ = 0` included. What is used
  instead is `Limit.gevBound_shearMulCoeff_bracket_of_support`, which pays for the growth with half
  the Gevrey radius — free here, and unavailable in `eq:P08-main` itself, where the constant must be
  `ε`-free.
- **`hconj` does not appear.** `Limit.QuadEstLicence` carries no cancellation clause, so
  `MATH-P08-Wreal` is not needed for the estimate half.
- **The whole module runs at the single exponent `P.s` since R2 Stage C.** Every shear this
  discharge builds sits on `Limit.sepsMoment ε a`, which carries a Gevrey envelope at *every* radius
  at `P.s` (`Limit.gevBoundEveryRadius_sepsMoment`) from `henv` alone; the three shear producers
  `gevBound_shearMulCoeff_of_support` / `_bracket_of_support` are exponent-generic, so the shears
  inherit that. Nine of the eleven analytic fields therefore charge all of their decay to the
  regularized slot and read the raw family only through its sup bound.
- **`hgev` survives, retyped, and only `hfin`/`hfinD` read it.** They are statements about the raw
  family's own weighted square at the weight radius `lam P t`, and no regularization elsewhere
  supplies them. So the hypothesis is now
  `∃ λ' G, lam P t < λ' ∧ GevBound λ' P.s G (a α)`: exponent `P.s`, with a **radius gap** in place
  of the exponent gap `P.s < P.sstar` that
  `Limit.exists_sobolevGevreyWeight_gevBound_exp_le` used to spend (that lemma is false at equal
  exponents — `MATH-MAIN-same-exponent`). This is strictly weaker than the old `P.sstar` hypothesis,
  by `Limit.gevBoundEveryRadius_of_gevBound_sstar`, and it is free for every consumer:
  `LandauDamping.lam_lt_lam1` puts `lam P t` strictly below `P.lam1`, and the carrier of
  `Limit/Existence/Gevrey/` carries an envelope at every radius below `P.lam1`.
- **`hmeas` and `hrho` are passed through unchanged** — they are literally two of the module's own
  hypotheses, because the source states them (`ass:P08-S`, `ass:P08-R`) and nothing derives them.
- **The multi-index bookkeeping.** `α - γ` and `α - γ - e_j` stay inside
  `MultiIndex.multiIndexLeDeg d ⌊P.m⌋` by `Nonlinear.mem_multiIndexLeDeg_sub`, which is what lets
  the Gevrey envelope of the truncated range serve the first slot of every mismatch row.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **No `alignment:` rows.** `eq:P08-V`, `eq:P08-Sin` and `eq:P08-Sout` have their rows on
  `landaudamping_limit_forcing_quaderror.md` and `landaudamping_limit_forcing_quadmismatch.md`; this
  module discharges their licence bundle and formalizes no displayed statement of its own.
- **`HYG-axioms-audit-hard-cap`** — not added to `Meta/AxiomsAudit.lean`.
