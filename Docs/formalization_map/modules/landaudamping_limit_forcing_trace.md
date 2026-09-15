---
module_path: LandauDamping/Limit/Forcing/Trace.lean
import_path: LandauDamping.Limit.Forcing.Trace
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-T
    declaration: streamNormA_bareTrace_le_enerFun
    status: partial
    divergence: "The label's density-energy trace bound (T), proved on the COEFFICIENT carrier at
      the BARE density trace and on the FULL lattice: the density trace is taken bare
      (`Limit.bareTrace`, no `J_eps` regularizer) and on the full lattice, where the source's
      `A rho_eps` is the regularized trace and, in `Rho_eps`'s own convention, the punctured one;
      GATE P21-B and GATE P21-D record both departures (`DEC-P21-trace-regularizer`,
      `DEC-P21-zero-mode`, `LBL-P07-F4`). The label additionally asks for a constant `C_T`
      independent of `eps` AND of `t`; this declaration's constant is eps-free but still carries
      `lam P t`, and the `t`-uniformity is `streamNormA_bareTrace_le_enerFun_uniform`. The energy
      side is `EnergyBootstrap.enerFun`, the coefficient-carrier surrogate of the label's
      `sum_{|alpha| <= m} ||B v^alpha f_eps(t)||_{L^2}`. Since GATE P22-A the density order is a
      parameter `r <= sigma + 1` rather than the fixed `sigma + 1`; the landed form is the
      instance `r := P.sigma + 1` and `Limit.traceRof` consumes `r := P.sigma`, the label's own
      order (`DEC-P22-density-order`)."
  - label: eq:P08-T
    declaration: streamNormA_bareTrace_le_enerFun_uniform
    status: partial
    divergence: "The label's density-energy trace bound (T) with a constant that is `t`-uniform and
      eps-free, which is what the label's `C_T < infinity, independent of eps and t` asks for, and
      bound outside the `t` quantifier. Narrower than the label in exactly one recorded way, and it
      is not introduced here: the density trace is taken bare (`Limit.bareTrace`, no `J_eps`
      regularizer) and on the full lattice, where the source's `A rho_eps` is the regularized trace
      and, in `Rho_eps`'s own convention, the punctured one; GATE P21-B and GATE P21-D record both
      departures (`DEC-P21-trace-regularizer`, `DEC-P21-zero-mode`, `LBL-P07-F4`). The obstruction
      `MATH-P08-trace` clause (b) prices -- the uniform-in-eps Gevrey-weighted approximate-identity
      estimate for `theta-hat_eps` -- is thereby BYPASSED on this carrier, not solved. The energy
      side is `EnergyBootstrap.enerFun`, the coefficient-carrier surrogate of the label's
      `sum_{|alpha| <= m} ||B v^alpha f_eps(t)||_{L^2}`. Since GATE P22-A the density order is a
      parameter `r <= sigma + 1`; the landed form is `r := P.sigma + 1` and `Limit.traceR_le_enerFun`
      consumes `r := P.sigma`, the label's own order (`DEC-P22-density-order`)."
tags:
  - landau-damping
  - p21
  - p08
  - trace
  - gevrey
  - density
  - energy-bootstrap
  - forcing
---

# `LandauDamping/Limit/Forcing/Trace.lean`

P21 Part A, items A2–A5: **the bare density trace is dominated by the Gevrey energy**, with a
`t`-uniform, `eps`-free constant. This is `GlobalData09.hTr` for an arbitrary velocity-moment
family; `Limit/Forcing/TraceR.lean` packages it as the P09 scalar `R` and instantiates it at a
constructed solution.

## Main definitions

- `punctStreamNormA` — the Gevrey-weighted density norm on the PUNCTURED lattice `Z^d_*`, the index
  set `Rho_eps` and `rhoIntegrand` use. `Limit.traceRof` is this norm at order `P.sigma`.

## Main theorems

- `streamNormA_mono_order` — `Background.streamNormA` increases with its Sobolev order, from
  `CylinderFourier.sobolevGevreyWeight_mono_sigma`. Carries the summability of the LARGER side,
  which is load-bearing because `streamNormA` is a `tsum` and hence `0` on a non-summable family.
- `ennStreamNormA_bareTrace_le_tsum_fiber_sup` — the streaming line `eta = t·k` is ONE point of the
  velocity-frequency fibre, so `ofReal (streamNormA r' ... (bareTrace (a 0) t))` is at most the
  `l^2(k)` norm of the order-`r` fibre suprema for any `r' <= r`, in `ℝ≥0∞` and with no summability
  hypothesis.
- `streamNormA_bareTrace_le_enerFun` — `eq:P08-T` at the bare trace, at any density order
  `r <= P.sigma + 1`, with the `t`-dependent constant `Csup d ⌊m⌋₊ (lam P t) P.s (P.sigma+1)`.
- `streamNormA_bareTrace_le_enerFun_uniform` — the same with the constant frozen at `lam P 0`:
  `t`-uniform, `eps`-free, bound outside the quantifier. **The deliverable of P21 Part A.**
- `punctStreamNormA_nonneg`, `punctStreamNormA_le_streamNormA` — the punctured norm is a
  `Real.sqrt`, and it is dominated by the full one UNCONDITIONALLY: deleting the single mode
  `k = 0` cannot restore summability, so the two junk branches agree.

## Mathematical role

`GlobalData09.hTr` needs `||A rho(t)||_{l^2_k} <= C_T · E(t)` with `C_T` free of `eps` and of `t`.
`MATH-P08-trace` prices that as open, because in the source the trace is of `J_eps f_eps` and the
transfer to `S_eps f_eps` needs a uniform-in-`eps` Gevrey-weighted approximate-identity estimate for
`theta-hat_eps` that P04 declines. **On the coefficient carrier the density is available bare**
(`Limit.bareTrace`, and `Limit.densityTrace_eq_bareTrace` is an outright `rfl`), and at the bare
trace the whole content of (T) is two steps:

1. `le_iSup` — the streaming line is one point of the fibre;
2. `FieldTrace.tsum_fiber_sup_le` (`lem:P11-sup`) — the `l^2(k)` norm of the fibre suprema is at
   most `Csup · sum_{|alpha| <= q} M(Psi · a_alpha)^{1/2}`, whose right-hand side IS
   `Csup · enerFun` once `FieldTrace.ofReal_sqrt_toReal` turns each `weightedCoeffSq ^ (1/2)` into a
   `gevreyNormB`.

`Csup_mono_mu` at `lam(t) <= lam(0)` then freezes the constant. No `theta_eps` transfer and no
`eps` appear anywhere in the module.

## Downstream users

`LandauDamping/Limit/Forcing/TraceR.lean` (`Limit.traceR_le_enerFun`, hence
`Limit.traceR_of_globalData13_clauses`), through `punctStreamNormA_le_streamNormA` and the density
order `r := P.sigma`. `streamNormA_mono_order` was P21's bridge from P07's order-`sigma` density
norm to `Limit.traceR`'s order-`sigma + 1` one; GATE P22-A removed the need for it in
`Limit/Forcing/Assembly.lean`, and it is retained as a landed lemma with no current consumer.

## Compatibility notes

- **`hfin` is spent in exactly one place** — turning the `ℝ≥0∞`-valued `weightedCoeffSq ^ (1/2)`
  into the real `gevreyNormB`. Without it the real side is the junk value `0` while the
  extended-real side is `⊤`, and the statement would be false.
- **`0 <= t` is used once**, in `..._uniform`, and only for `lam_le_lam_zero`. It is genuine: the
  Gevrey radius grows without bound below the origin, so no `t`-uniform constant exists on all
  of `ℝ`.
- **No sign condition on the weight parameters** in `streamNormA_mono_order` or
  `ennStreamNormA_bareTrace_le_tsum_fiber_sup`; the blueprint's `hlam`/`hmu` slots turned out to be
  unnecessary (`sobolevGevreyWeight_mono_sigma` needs no `lam` hypothesis, and the `ℝ≥0∞` chain
  needs none either) and were dropped, which strengthens both statements.
- **`Summable.tsum_le_tsum`, not `tsum_le_tsum`** — the unqualified name no longer exists at this
  Mathlib pin.

## Deferred tasks

- None. The punctured-lattice restatement that GATE P21-D branch (D-ii) and `DEC-P21-zero-mode`
  deferred is **carried out** here, as `Limit.punctStreamNormA` plus the unconditional comparison
  `Limit.punctStreamNormA_le_streamNormA`, and it cost what P21 predicted: nothing.
