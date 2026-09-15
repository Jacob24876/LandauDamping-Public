---
module_path: LandauDamping/Limit/Smoothing/GaussianGain.lean
import_path: LandauDamping.Limit.Smoothing.GaussianGain
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-Smap
    declaration: sepsSymbol_le_gain
    status: partial
    divergence: "Two divergences, both recorded rather than absorbed. (1) PROVENANCE: the
      blueprint labels this item `eq:P00-Seps-bd`, and that label exists in NO file of
      `IntakeTex/` -- re-verified here by grep over all 14 packets, and it is `AGENTS.md`'s fourth
      measured provenance defect (`RegularizedProfileGWP.lean:163` cites it too). The label these
      declarations carry is `lem:P00-Smap` (`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`
      line 225). (2) STATEMENT: `lem:P00-Smap`'s displayed conclusion is a norm bound on `X_*`;
      what is proved here is the sharp form of the domination step inside its PROOF (the source
      writes `|p_{a-b}(eps,eta)| m_eps(k,eta) <= C_{eps,a}`, i.e. the Gaussian dominates the
      polynomial, with an unspecified constant), sharpened to a decaying bracket bound
      `sigma_eps <= C_N(eps) <k,eta>^{-N}` with the exact maximum as constant, on the coefficient
      carrier. No norm and no `X_*` appears in this module."
  - label: lem:P00-Smap
    declaration: sobolevNormQ_Seps_le_gain
    status: partial
    divergence: "The `S_eps` half of the label, transported to the coefficient carrier
      (`sobolevNormQ`, where the velocity moments are explicit indices) rather than the source's
      Gevrey-weighted `X_*` (where they live in the measure), and sharpened from the source's
      `<= C_{eps,T} ||h||` at equal order to an ORDER GAIN of `N` velocity-frequency orders at cost
      `C_N(eps) = O(eps^{-N})`. Strictly stronger than the source at `N >= 1` and equal to the
      landed contraction at `N = 0` (`sobolevNormQ_Seps_le_of_gain`), but on a different carrier, so
      neither statement implies the other."
tags:
  - landau-damping
  - p18
  - gaussian-symbol
  - smoothing
  - order-gain
---

# `LandauDamping/Limit/Smoothing/GaussianGain.lean`

P18 Layer A: the Gaussian order gain, at the sharp constant. `A3`'s `S_eps` half needs more than
"the Gaussian is a contraction": on the coefficient carrier the streaming bracket `D_t` costs one
Sobolev order and nothing in the moment Leibniz expansion of `S_eps` buys it back at `gamma = 0`,
where the symbol is `sigma_eps` itself and no derivative has been taken. So that summand must be
priced by the Gaussian's own decay, which is this module.

**This is the only `eps`-dependent constant P18 introduces**, and `sepsGainConst` is the only place
a factor `eps^{-N}` enters the packet. That is `rem:P08-eps-dep` localized to one summand.

## Main definitions

- `sepsGainConst` — the sharp `N`-th order gain constant `C_N(eps) = (N/(2 eps^2))^{N/2} e^{-N/2}`,
  the exact maximum of `u -> u^{N/2} e^{-eps^2 u}` on `[0, infinity)`. `O(eps^{-N})` as `eps` goes
  to `0`; equal to `1` at `N = 0`.

## Main theorems

- `sepsGainConst_nonneg` — no sign hypothesis on `eps` is needed: `eps` enters only through
  `eps^2`, and `Real.rpow` of a nonnegative base is nonnegative.
- `sepsGainConst_zero` — `C_0(eps) = 1`. **Load-bearing**: it is what makes the order-gain bound
  agree at `N = 0` with the landed contraction `Limit.sobolevNormQ_Seps_le`, whose constant is `1`.
- `sepsSymbol_le_gain` — the pointwise order gain
  `sigma_eps(k,eta) <= C_N(eps) <k,eta>^{-N}`, off `Analysis.rpow_mul_exp_neg_le`
  (`AnalysisBase`, the SHARP `u^p e^{-cu} <= (p/c)^p e^{-p}`) at `p = N/2`, `c = eps^2`,
  `u = <k,eta>^2`. No slack is available and none is taken.
- `norm_seps_symbol_le_gain` — the same bound in the shape
  `Limit.sobolevNormQ_symbol_mul_le`'s domination slot wants: a `C`-valued symbol with
  `||mu(k,eta)|| <= C <k,eta>^n` at `n = -N`.
- `sobolevNormQ_Seps_le_gain` — **`A3`'s `S_eps` half at arbitrary order gain**:
  `||S_eps c||_{H^q} <= C_N(eps) ||c||_{H^{q-N}}`, with the finiteness of the left-hand side. This
  is the estimate whose `Xast` analogue needs a mixed-transform convolution theorem
  (`MATH-P16-smoothing-xast`); here the free signed exponent of the landed multiplier lemma is all
  that is required.
- `weightedCoeffSq_Seps_gain_ne_top` — the finiteness half, named on its own, because
  `sobolevNormQ` is a `toReal` and every downstream triangle inequality is vacuous without it.
- `sobolevNormQ_Seps_le_of_gain` — **the `N = 0` consistency check, as a theorem.** It re-derives
  the landed contraction `Limit.sobolevNormQ_Seps_le` FROM the order-gain form, so a wrong constant
  could not pass: `AGENTS.md`'s "a check built from the same assumption as the change cannot
  falsify it". The only gap to the landed statement is the hypothesis `0 < eps`, which the
  contraction does not need and which the order gain spends on `0 < eps^2`.

## Mathematical role

The `gamma = 0` price of P18 Layer B's moment Leibniz expansion, and hence the single point at
which `A3`'s `D_t S_eps` half becomes `eps`-dependent on this carrier. Every other summand is
priced `eps`-free by the landed `Limit.sobolevNormQ_sepsDerivSymbol_mul_le`.

## Downstream users

`Limit/Smoothing/MomentSum.lean` (`sobolevNormQ_sepsMoment_le_gain_one`, via
`Limit.sepsMomentTerm_zero`), and through it `Limit/Smoothing.lean` and
`Limit/ClosureTable.lean`.

## Compatibility notes

- The blueprint's `eq:P00-Seps-bd` does not exist in `IntakeTex/`; see the `alignment:` block. The
  label resolved against the tex is `lem:P00-Smap`.
- `Analysis.rpow_mul_exp_neg_le` lives in `AnalysisBase/Analysis/PolyExpSharp.lean` and is imported
  directly rather than through `Gevrey/XastBridge/Bridge.lean`, which is the only other importer.

## Deferred tasks

None. `sobolevNormQ_Seps_le_gain` is already stated at arbitrary `N`; what is deliberately unbuilt
is the *moment-sum* order gain at `N >= 2` (`MATH-P18-sepsMoment-gain-N`), which is Layer B's
business, not this module's.
