---
module_path: LandauDamping/Limit/Existence/Barrier/Gronwall.lean
import_path: LandauDamping.Limit.Existence.Barrier.Gronwall
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
tags:
  - landau-damping
  - p20
  - barrier
  - gronwall
  - promotion-candidate
---

# `LandauDamping/Limit/Existence/Barrier/Gronwall.lean`

P20 barrier: **the two tools item 10 runs on**, neither of them about Landau damping.

## Main definitions

- `envSup` — the least constant of `Limit.EnvBound`, as a real number:
  `envSup q0 c = sup_{k,eta} <k,eta>^{q0} ||c(k,eta)||`. `Limit.EnvBound` is a `Prop` by design, and
  a Grönwall over time needs a real-valued function. **Junk-tolerant, and the junk is the point to
  watch**: without an `EnvBound` hypothesis the range is unbounded above and `sSup` is `0`.

## Main theorems

- `gronwallBound_le_mul_exp` — Mathlib's `gronwallBound delta K eps x` is dominated by
  `(delta + eps.x) exp(K.x)` at nonnegative data. The content is `e^u - 1 <= u e^u` for `u >= 0`,
  which is `Real.add_one_le_exp` at `-u` multiplied by `e^u`; that is where the `1/K` cancels, which
  is why the closed form is usable uniformly in `K`.
- `le_mul_exp_of_integral_le` — **Grönwall from an integral inequality**, with a closed-form
  conclusion: `Y(t) <= Y_0 + int_0^t (a + b Y)` on `[0, sigma]` implies
  `Y(t) <= (Y_0 + a.sigma) exp(b.sigma)` there. `Y` is asked only for continuity and nonnegativity.
- `bddAbove_envSup_range` — the defining range is bounded above by any envelope constant.
- `envBound_envSup` — `envSup` is itself an envelope constant.
- `envSup_le` — and it is the least one.
- `envSup_nonneg` — nonnegativity.
- `envSup_le_add_of_sub` — `envSup` moves by at most the envelope of the difference. This is the
  modulus of continuity that turns a time-Lipschitz field into a continuous `envSup`, and it is the
  only place item 10 spends the class's `hlip`.

## Mathematical role

Mathlib's Grönwall (`norm_le_gronwallBound_of_norm_deriv_right_le`) is stated for a function with a
right derivative. The barrier's envelope is a supremum over `(k, eta)` of continuous functions and
has none, while what the Duhamel identity delivers is the integral inequality
`Y(t) <= Y_0 + int_0^t (a + b Y)`. The bridge is standard: the right-hand side *is* differentiable,
it dominates `Y`, and Mathlib's Grönwall applies to it. The differentiability is manufactured by
**clamping** `Y` to the interval (`u |-> Y(max 0 (min sigma u))`), which makes it continuous on all
of `R` without changing it on `[0, sigma]`; the primitive of the resulting continuous integrand is
then differentiable everywhere by the fundamental theorem of calculus, which removes the endpoint
problem a bare `ContinuousOn` would leave at `x = 0` and `x = sigma`.

## Compatibility notes

- **The lower semicontinuity of `envSup` is the precise reason the barrier needs an a-priori local
  bound.** `envSup q0 (w t)` is a supremum of functions continuous in `t`, so `{t | envSup <= M}` is
  closed — the easy half of a continuous induction — but nothing makes it upper semicontinuous, and
  a bound on `[0, t]` gives none on `[t, t + delta]`. See `Limit/Existence/Barrier/Main.lean` and
  `DEC-P20-barrier-local-boundedness`.
- **`gronwallBound_le_mul_exp` and `le_mul_exp_of_integral_le` carry no Landau-damping content** and
  belong in `AnalysisBase` beside its other ODE utilities. They are landed here, in the packet that
  needs them, with a promotion entry (`PROM-P20-barrier-atoms`, extended in the same commit),
  exactly as items 1 and 5 of this blueprint were. `envSup` is **not** a promotion candidate: it is
  the least constant of this repository's `Limit.EnvBound`.
- `gronwallBound_le_mul_exp`'s `_hdelta : 0 <= delta` is carried and unused — `delta` appears with
  the same coefficient `exp(K.x)` on both sides — following the precedent of
  `FieldTrace.densityTrace_bound`'s `_hq`.
- No `alignment:` rows: `eq:P00-Y-ode`'s own Grönwall is applied in
  `Limit/Existence/Barrier/EnvGrowth.lean`, and these are only its two ingredients. `source:` is set
  because the module exists for that application.

## Downstream users

`Limit/Existence/Barrier/EnvGrowth.lean` (item 10) and, through it,
`Limit/Existence/Barrier/Main.lean` (item 11).

## Deferred tasks

- `PROM-P20-barrier-atoms` — extended in this commit to cover the two scalar Grönwall lemmas.
- `DEC-P20-barrier-local-boundedness` — `envSup`'s semicontinuity is the measurement behind it.
