---
module_path: LandauDamping/Limit/Smoothing/MomentSum.lean
import_path: LandauDamping.Limit.Smoothing.MomentSum
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-Smap
    declaration: sobolevNormQ_sepsMoment_le
    status: partial
    divergence: "The `S_eps` half of the label at ONE velocity-moment index, on the coefficient
      carrier (`sobolevNormQ`, moments as explicit indices) rather than the source's Gevrey-weighted
      `X_*` (moments in the measure `mu`), and with the source's unspecified `C_{eps,T}` replaced by
      the explicit `eps`-FREE per-index price `sum_{g <= a} C(a,g) Sigma^{(|g|)}`. Two hypotheses
      differ from the blueprint's display: an a.e.-strong measurability hypothesis is ADDED (not
      optional -- the finiteness conjunct and `Limit.sobolevNormQ_finsetSum_le` both need it, and it
      is the same `coeffMeasure`-level shape the dep carries), and the blueprint's `P` and
      `|alpha| <= floor P.m` are DROPPED as unused, which makes the statement strictly stronger."
  - label: lem:P00-Smap
    declaration: sobolevNormQ_sepsMoment_le_gain_one
    status: partial
    divergence: "Weaker than a single-constant order-gain bound: the constant is the sum of the two
      branches' constants rather than a single closed form, because the `gamma = 0` term of the
      Leibniz expansion is the only one for which the Gaussian itself must pay for the gained order,
      at cost `O(eps^{-N})`, while every `gamma != 0` term gains at least one order eps-free. Also:
      stated at `N = 1` only (`GATE G-C` branch (b); the general-`N` form is the deliberate
      deferral `MATH-P18-sepsMoment-gain-N`), on the coefficient carrier rather than the source's
      `X_*`, and with the added measurability hypothesis recorded on
      `sobolevNormQ_sepsMoment_le`."
  - label: lem:P00-Smap
    declaration: xlowNorm_sepsMoment_le
    status: partial
    divergence: "The `S_eps` half at arbitrary velocity-moment budget, on the coefficient carrier's
      `X_low` rather than the source's Gevrey-weighted `X_*`, and with a constant carrying the
      multi-index count `N_m = #{a : |a| <= floor P.m}` in addition to `Gamma_{floor P.m}`. The
      count is not slack that better bookkeeping removes: the blueprint's displayed collapse to
      `Gamma`-only is FALSE for `d >= 2` and `floor P.m >= 2`, counterexample in the module
      docstring and in the register entry `MATH-P18-xlow-cardinality`. Sharper than the source in
      one respect -- the constant is `eps`-FREE, where the source carries `C_{eps,T}`."
tags:
  - landau-damping
  - p18
  - smoothing
  - velocity-moments
  - order-gain
---

# `LandauDamping/Limit/Smoothing/MomentSum.lean`

P18 Layer B, part 2: **`A3`'s `S_eps` half at arbitrary velocity-moment budget** — the
`Finset.Iic` sums over `Limit/Smoothing/Term.lean`'s named summands, and the `X_low` sum over the
moment index.

`xlowNorm_sepsMoment_le` is the declaration `DEC-GA-carrier`'s trigger names, and
`sobolevNormQ_sepsMoment_le` is the one whose length that gate's failure condition was about: it is
**55 lines including its docstring**, against a threshold of ~200, so GATE G-A's measurement is
confirmed.

## Main theorems

- `sobolevNormQ_sepsMoment_le` — the honest per-index Leibniz price,
  `||(S_eps b)_a||_{H^q} <= sum_{g <= a} C(a,g) Sigma^{(|g|)} ||b_{a-g}||_{H^q}`, with the
  finiteness of the left-hand side. **The constant is `eps`-free term by term**, and that
  independence is the content of the item.
- `sobolevNormQ_sepsMoment_le_gamma` — the same with the constants collapsed into
  `Gamma_{floor P.m}`, still `eps`-free. The shape Layer C's lower-moment remainder consumes, where
  no order has to be bought back.
- `sum_Iic_sobolevNormQ_le` — a `Finset.Iic` sum of data norms costs one cardinality factor:
  `sum_{g <= a} ||b_{a-g}||_{H^q} <= N_m ||b||_{X_low(q)}`, because `g <= a` forces
  `|a - g| <= |a| <= floor m` and `Finset.Iic a` sits inside `multiIndexLeDeg d (floor m)`.
- `sobolevNormQ_sepsMoment_le_gain_one` — **the estimate that buys back the order the streaming
  bracket spends.** `||(S_eps b)_a||_{H^q} <= (C_1(eps) + Gamma_{floor m}) sum_{g <= a}
  ||b_{a-g}||_{H^{q-1}}`, by a TERMWISE case split (not a split of the sum): at `gamma = 0`
  Layer A's Gaussian gain at `N = 1`, at `gamma != 0` the `eps`-free bracket gain plus
  `Limit.sobolevNormQ_mono_exponent`. Without it there is no Picard iteration on this carrier at
  all (section 4.4(iv) of the endgame strategy document).
- `xlowNorm_sepsMoment_le` — **`A3`'s `S_eps` half at arbitrary budget**,
  `||S_eps b||_{X_low(q)} <= N_m Gamma_{floor m} ||b||_{X_low(q)}`. Its constant depends on
  `(d, floor P.m)` and on **nothing else** — not on `eps`, not on `t`, not on `q`. The
  `eps`-independence is the content, and it is the half of `A3` this carrier gives away for free.
  This is the estimate whose `Xast` analogue is the blocked `MATH-P16-smoothing-xast`.

## Mathematical role

The `S_eps` half of `A3` on the coefficient carrier. Layer C adds the `D_t S_eps` half and the
joint bound; the `eps`-dependence lives entirely there, at the one summand
`sobolevNormQ_sepsMoment_le_gain_one` pays the Gaussian for.

**The claim to be careful with**: `xlowNorm_sepsMoment_le`'s constant is `eps`-free;
`Limit.smoothing_bound_xlow`'s is not. Any wording that says "`A3` holds with an `eps`-free
constant on this carrier" without the `D_t` qualification is false, and that sentence class is the
one `run_acceleration.md` section 6 measured eleven falsified instances of.

## Downstream users

`Limit/Smoothing.lean` (Layer C, items 9-11) and `Limit/ClosureTable.lean` (the outer `S_eps` of
`Limit.regQuadMoment`).

## Compatibility notes

- `GATE G-C` was answered `N = 1`. The general-`N` order gain is registered as
  `MATH-P18-sepsMoment-gain-N` and is **not** left as a `sorry`.
- The cardinality factor of `xlowNorm_sepsMoment_le` propagates into `Limit.smoothingConst`,
  `Limit.quadConst` and every Layer D constant. Registered as `MATH-P18-xlow-cardinality`, with the
  counterexample that makes the clean form false rather than merely unproven.
- `lem:P08-vSeps-norm` (`Gevrey/Nonlinear/VelocityNorm.lean`) is the same mathematics on the
  `l^2_k L^2_eta` carrier at the Gevrey weight. These scripts are read off it; it is cited, not
  re-derived, and `formalization_index.py check` would not catch a duplication because the names
  differ.

## Deferred tasks

`MATH-P18-sepsMoment-gain-N` (the general-`N` order gain), `MATH-P18-xlow-cardinality` (the sharp
`X_low` constant, without the multi-index count).
