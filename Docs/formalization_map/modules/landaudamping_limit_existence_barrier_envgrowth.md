---
module_path: LandauDamping/Limit/Existence/Barrier/EnvGrowth.lean
import_path: LandauDamping.Limit.Existence.Barrier.EnvGrowth
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-continuation
    declaration: envBound_le_of_duhamel
    status: partial
    divergence: "The constant is horizon-graded (`sigma` appears), which is faithful to the label
      but is GATE P20-A's departure from the landed hypothesis shape
      (`DEC-P20-barrier-horizon-uniform`). Four further weakenings. (1) The estimate is two-sided
      in time, where the source states `[0, T]`. (2) It inherits item 7's added conjugate-symmetry
      hypotheses on `W-hat` (`MATH-P08-Wreal`) and on the solution -- the latter propagated from
      the datum by `Limit.conjSymmetric_of_duhamel` rather than assumed. (3) It needs `q0 > d`
      (`MATH-P20-barrier-q0-threshold`), which the landed consumers' `0 <= q0` does not imply.
      (4) It assumes the solution already lies in the envelope space on the window with some
      constant `S` -- which does NOT appear in the conclusion -- where the source has
      `f_eps in C([0,T]; X_*)` by membership; GATE P20-C branch (C-i) does not supply that, and
      adding it is the open gate `DEC-P20-barrier-local-boundedness`. The bound is measured on the
      pointwise weighted envelope `Limit.EnvBound` on the coefficient carrier rather than in
      `X_*`, as every statement in this chain is."
tags:
  - landau-damping
  - p20
  - barrier
  - gronwall
  - continuation
  - existence-theory
---

# `LandauDamping/Limit/Existence/Barrier/EnvGrowth.lean`

P20 barrier, item 10: **`eq:P00-continuation`, the envelope bound**.

    sup_{[-sigma,sigma]} ||f_eps||_{X_*}  <=  ( ||f_{eps,in}||_{X_*} + C_{eps,sigma} ) . exp( C_{eps,sigma} )

with `C_{eps,sigma}` built from the `L^2` size of the datum. This is the second of the packet's two
Grönwalls and the one `prop:P00-continuation` actually displays.

## Main definitions

- `barrierL2Bound` — the horizon's `L^2` budget `N-bar = N_in exp(kappa_eps sigma)`: the largest
  `L^2` norm item 9 permits the solution on the window.
- `barrierForcing` — the forcing `a` of `eq:P00-Y-ode`, item 4's `S`-free summand at `N-bar`.
- `barrierRate` — the rate `b` of `eq:P00-Y-ode`, item 4's coefficient of the envelope at `N-bar`.
- `barrierConst` — **the barrier constant** `B(sigma) = (S_in + a.sigma) exp(b.sigma)`, built from
  the parameters and the datum alone.

## Main theorems

- `barrierL2Bound_nonneg`, `barrierForcing_nonneg`, `barrierRate_nonneg`, `barrierConst_nonneg` —
  the four named constants' positivity lemmas.
- `envBound_le_of_duhamel` — **item 10**: a Duhamel solution that stays in the envelope space on
  the window obeys `EnvBound q0 (B sigma)` there, with `B sigma` fixed in advance from the datum.

## Mathematical role

Item 9 bounds the solution's **low** norm by a quantity that does not see its envelope. Item 4's
closure constant `Limit.rhsEnvConstLin` is **affine** in the envelope with the field factor spent in
the low norm. Substituting the first into the second gives `Y' <= a + b Y` with coefficients fixed
in advance by `(eps, q0, sigma, C_W, gamma, S_{f0}, N_in)`, and `Limit.le_mul_exp_of_integral_le`
integrates it. The landed high-norm closure `Limit.rhsEnvConst` is quadratic and gives
`Y' <= A Y + D Y^2`, which the blueprint's `sympy` check measured as blowing up in finite time —
exactly the gap the two-norm architecture exists to cross.

Six steps: (i) `Limit.regIterZero_of_duhamel` turns the hypotheses into a class, whose `hlip` makes
`Limit.envSup q0 (w .)` Lipschitz, hence continuous; (ii) item 9 bounds the low norm on the open
window by `N-bar`, with no reference to `S`; (iii) item 4 at `N := N-bar` bounds the vector field's
envelope by `a + b.Y(u)`; (iv) the Duhamel identity, read through
`intervalIntegral.norm_integral_le_of_norm_le` at each frozen `(k, eta)` and then supremised, gives
`Y <= S_in + int (a + b Y)`; (v) `Limit.le_mul_exp_of_integral_le` closes it, forward and then after
the reflection `s |-> -s` (`intervalIntegral.integral_comp_neg`); (vi)
`Limit.envBound_of_envBound_interior` carries the result to `+-sigma`.

## Compatibility notes

- **The blueprint's proposed continuous induction is not what is done, and cannot be.** The
  blueprint flags item 10 as *"the one item whose Lean shape I am least confident about"* and
  proposes a continuous induction on `{t | forall s in [0,t], EnvBound q0 (B sigma) (w s)}`, *"using
  branch (C-i)'s continuity to make that set closed"*. That set **is** closed —
  `Limit.envSup q0 (w .)` is a supremum of functions continuous in `t`, hence lower semicontinuous —
  which is the half the blueprint names. The other half fails: nothing makes it upper
  semicontinuous, and C-i's slots are pointwise in `(k, eta)` and supply no modulus uniform in the
  frequency, so a bound on `[0, t]` gives none on `[t, t + delta]` and the openness half of the
  induction has no input. What replaces the induction is the hypothesis `henv` — one uniform
  envelope bound on the window whose constant `S` does **not** appear in the conclusion.
  `DEC-P20-barrier-local-boundedness` records the gate this opens.
- **`barrierConst` grows with the horizon**, through `Sigma_eps(q0,sigma)`, through the `(1+sigma)`
  of the streaming factor and again through the two explicit `.sigma`. That is GATE P20-A branch
  (A-i): `prop:P00-continuation`'s constant is horizon-graded and the landed single-`B` shape was
  strictly stronger than the source.
- At `sigma = 0` the constant is `S_in` exactly, which is what makes the degenerate horizon a
  genuine instance rather than a vacuity (used by item 11).
- `MATH-P20-barrier-q0-threshold` **binds** this module through items 1, 4, 8 and 9.

## Downstream users

`Limit/Existence/Barrier/Main.lean` (item 11), which quantifies this over `sigma` and `w`.

## Deferred tasks

- `DEC-P20-barrier-local-boundedness` — the `henv` hypothesis, and the measurement that it is
  exactly what the landed `hbarrier` slot lacks.
- `MATH-P20-barrier-q0-threshold` — binds here.
- `DEC-P20-barrier-horizon-uniform` — the horizon grading of `barrierConst` is the estimate side of
  that decision, now measured rather than predicted.
