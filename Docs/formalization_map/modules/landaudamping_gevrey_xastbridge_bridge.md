---
module_path: LandauDamping/Gevrey/XastBridge/Bridge.lean
import_path: LandauDamping.Gevrey.XastBridge.Bridge
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p14-global-bootstrap-closure
alignment:
  - label: lem:P14-bridge
    declaration: bridgeConst
    status: proved
    divergence: none -- this is the tex's displayed closed form
      `Ξ_br = e^{D_0}(p₀/c)^{p₀}e^{−p₀}` factor for factor, with `D_0` the landed
      `GevreyScalarInequalities.supGevrey (lam P 0) (r_*/2) (P.s/s_*)` and the remaining two
      factors the *attained* maximum of `u ↦ u^{p₀}e^{−cu}`. The row is recorded because gate
      G-C changed branch between blueprint revisions and the sharp route is what makes it exact.
  - label: lem:P14-bridge
    declaration: symbolB_mul_muInv_le
    status: proved
tags:
  - bootstrap-quantities
  - gevrey
  - xast
  - bridge
  - scalar-estimate
  - landau-damping
---

# `lem:P14-bridge` — the exponential-beats-polynomial bridge, with the source's constant

`𝖡(t,k,η)·μ(k,η)⁻¹ ≤ Ξ_br`, uniformly in `t ≥ 0`, `k ∈ ℤ^d` and `η ∈ ℝ^d`, where
`𝖡(t,·) = sobolevGevreyWeight (σ+1) (λ t) s` is the weight of `gevreyNormB` and
`μ = sobolevGevreyWeight 0 r_* s_*` is the `X_*` Gevrey weight.

## Why it is bounded, and why nothing else is needed

The bootstrap weight is Gevrey at exponent `s`; the `X_*` weight is Gevrey at the strictly larger
`s_*`. That single inequality `s < s_*` — P00's own hypothesis — is the whole mechanism, and the
proof never compares `r_*` to `λ₁` or `λ_∞`. `rem:P14-no-relation-needed` says so from the source
side and this module confirms it: `hr : 0 < rstar`, `hss : P.s < sstar`, `hss1 : sstar ≤ 1` are
the only hypotheses, and the first two are *free* at the intended instantiation.

## The substitution that makes it one-dimensional

Everything is a function of `X := ⟨k,η⟩^{s_*} ≥ 0` alone, via `Real.rpow_mul` and `s_* ≠ 0`:

- `⟨k,η⟩^{s} = X^{s/s_*}` — the exponent leg, closed by
  `GevreyScalarInequalities.rpow_mul_le_add_supGevrey` at `(c, μ, s) := (λ(0), r_*/2, s/s_*)`
  after `λ(t) ≤ λ(0)`;
- `⟨k,η⟩^{σ+1} = X^{(σ+1)/s_*}` — the polynomial leg, closed by
  `Analysis.rpow_mul_exp_neg_le` at `(p, c, u) := ((σ+1)/s_*, r_*/2, X)`.

## The constant is the source's, and that was a decision

Blueprint gate **G-C** was re-ruled between revisions. Revision 1 would have reused the landed
crude `polyExpSupConst`, which exceeds `(p₀/c)^{p₀}e^{−p₀}` by `max(1,·)·e^{r_*/2}` and would have
made both rows `partial`. Revision 2 rules for branch B: prove the *sharp* maximum in
`AnalysisBase` (`Analysis.rpow_mul_exp_neg_le`, blueprint item 17) and get `bridgeConst` exactly
equal to the tex's `Ξ_br`. Since `supGevrey (lam P 0) (r_*/2) (P.s/s_*)` was already *identical*
to the tex's `D_0` (checked symbolically and numerically at the blueprint gate), the whole
constant then matches factor for factor and both `alignment:` rows are `proved`.

## `r_*`, `s_*` are free here (gate G-D)

The scalar layer keeps `(rstar sstar : ℝ)` as free reals. Call sites pin `rstar := P.lam1`,
`sstar := P.sstar`, at which point all three hypotheses are landed facts (`P.hs`, `P.hsstar`,
positivity of `lam1`).

## Main definitions

- `bridgeConst` — `Ξ_br = e^{D_0}·(p₀/c)^{p₀}·e^{−p₀}`, the source's displayed closed form. The
  middle power is `Real.rpow`.

## Main theorems

- `bridgeConst_def` — the definitional unfolding.
- `bridgeConst_pos` — `0 < Ξ_br`. Takes `0 < sstar` in addition to `0 < rstar`; see
  "Compatibility notes".
- `symbolB_mul_muInv_le` — **`lem:P14-bridge`**: `𝖡(t,k,η)·μ(k,η)⁻¹ ≤ Ξ_br`, uniformly in
  `t ≥ 0`, `k`, `η`.

## Downstream users

`LandauDamping.Gevrey.XastBridge.Domination` — step 2 of `lem:P14-Xast-domination` is exactly one
application of `symbolB_mul_muInv_le`, after `sobolevGevreyWeight_inv` rewrites `μ⁻¹` as
`sobolevGevreyWeight 0 (−r_*) s_*`.

## Compatibility notes

- **`bridgeConst_pos` needs `0 < sstar`, which the blueprint's item 22 did not list.** This is not
  cosmetic: `Real.rpow` at a negative base is `|x|^y cos(πy)`, which changes sign, so at
  `sstar < 0` the middle factor of `bridgeConst` is not positive and need not even be nonzero.
  Every call site has `0 < P.s < s_*`.
- **`lam(t) ≤ lam(0)` is taken from `antitoneOn_lam`, not from `lam_le_lam_zero`.** The two are
  interchangeable here, but the antitone form *consumes* the `ht : 0 ≤ t` that
  `lem:P14-bridge`'s own statement carries ("for all `t ≥ 0`"), so `ht` is not an unused binder,
  and this call site is unaffected by the pending `DEC-10` Slice B change to
  `lam_le_lam_zero`'s signature. See "Deferred tasks".
- `Analysis.rpow_mul_exp_neg_le` lives in `AnalysisBase/Analysis/PolyExpSharp.lean` and is a
  general-purpose atom, not Landau-damping content.

## Deferred tasks

- No `sorry`/`admit`/`axiom`; clean under both `check_scratch.py` and `lake build`.
- **`DEC-10` Slice B adds `0 ≤ t` to `lam_le_lam_zero`.** This module does *not* call
  `lam_le_lam_zero`, deliberately (see "Compatibility notes"), so no call-site churn is owed
  here. Recorded so that a later reader does not "fix" the proof to use `lam_le_lam_zero` and
  reintroduce the churn.
- The constants `(rstar, sstar)` are free by gate **G-D**; pinning them at `P.lam1`/`P.sstar` is
  the downstream call sites' job and is not done here.
