---
module_path: LandauDamping/Limit/Existence/Barrier/L2Growth.lean
import_path: LandauDamping.Limit.Existence.Barrier.L2Growth
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: eq:P00-L2-growth
    declaration: mixedL2Norm_le_of_duhamel
    status: partial
    divergence: "Two-sided in time, where the source states `[0, T]`; and it inherits item 7's
      added conjugate-symmetry hypotheses -- on `W-hat` (`MATH-P08-Wreal`) and on the solution,
      the latter being propagated from the datum rather than assumed
      (`Limit.conjSymmetric_of_duhamel`). Three further differences were measured here and are not
      in the blueprint's printed wording. (1) The rate `Limit.l2GrowthRate` carries the horizon
      `T = sigma` and the bridge mass `sqrt(K(d,q0))`, which the source's `kappa_eps` does not,
      because the background term is measured through the ENVELOPE -- item 3 followed by item 1's
      bridge -- rather than in `L^2` directly; inside a horizon-graded barrier that costs nothing.
      (2) The estimate is stated on the OPEN window `(-sigma, sigma)`, where item 8's `HasDerivAt`
      has room, and not at the endpoints. (3) It assumes the solution already lies in the envelope
      space on the window with some constant `S`, which does not appear in the conclusion; the
      source obtains that from `f_eps in C([0,T]; X_*)` and GATE P20-C branch (C-i) does not supply
      it (`DEC-P20-barrier-local-boundedness`). The threshold `q0 > d` is
      `MATH-P20-barrier-q0-threshold`."
tags:
  - landau-damping
  - p20
  - barrier
  - gronwall
  - energy-identity
  - existence-theory
---

# `LandauDamping/Limit/Existence/Barrier/L2Growth.lean`

P20 barrier, item 9: **`eq:P00-L2-growth`, the exponential `L^2` bound**.

    ||f_eps(t)||_{L^2}  <=  ||f_{eps,in}||_{L^2} . exp( kappa_eps . |t| ) .

This is the first of the packet's two Grönwalls and the one that carries the whole architecture: it
is **closed** — its rate never sees the solution's envelope — and that is only true because the
quadratic term of `eq:reg-profile` contributes exactly nothing to the `L^2` energy (item 7,
`lem:P00-L2`). Without the cancellation the inequality would be `Y' <= A Y + D Y^2`, which the
blueprint's `sympy` check measured as blowing up at `t* = A^{-1} log(1 + A/(D Y_0))`.

## Main definitions

- `l2GrowthRate` — the rate `kappa_eps = sqrt(K(d,q0)) . Sigma_eps(q0,T) . C_fld(eps,C_W,gamma) .
  S_{f0}` on this carrier. Never evaluated; only its nonnegativity is read.

## Main theorems

- `memLp_two_of_envBound` — an envelope bound above the dimension puts the uncurried field in
  `L^2(count (x) volume)`, in the shape `Limit/CauchyRepair/PairingAlgebra.lean`'s additivity
  lemmas consume.
- `re_coeffPairing_regProfileRhsZero_eq_neg_regBg` — `eq:P00-L2-identity`: only the background term
  drives the `L^2` energy, `Re <c, R_eps(t,c)> = -Re <c, F_eps[c].grad_v f0>`. Item 7 plus the
  splitting of the pairing, which a `tsum` of Bochner integrals does not do for free.
- `l2GrowthRate_nonneg` — the named constant's positivity lemma.
- `abs_re_coeffPairing_regProfileRhsZero_le` — the **closed** differential inequality, on the
  modulus: `|d/ds ||w(s)||^2_{L^2}| <= 2 kappa_eps ||w(s)||^2_{L^2}`.
- `mixedL2Norm_le_of_duhamel` — **item 9**, both directions of time.

## Mathematical role

Three landed inputs and no fourth. Item 7 removes the quadratic term from the pairing — the only
place the conjugate symmetry of `W-hat` and of the solution is used. Item 8 differentiates
`||.||^2_{L^2}` under `sum_k int d_eta`, its `hderiv` slot supplied by
`Limit.hasDerivAt_of_duhamel_of_envBound`. Items 1 and 3 bound what is left by Cauchy-Schwarz
(`Limit.abs_re_coeffPairing_le`) against the background term's own `L^2` size, which item 3 bounds
with the field factor in the **low** norm — so the result is `kappa . ||w||^2_{L^2}` and not
`kappa . ||w||_{L^2} . ||w||_{X_*}`.

The window is two-sided, so the scalar Grönwall is run twice: Mathlib's
`norm_le_gronwallBound_of_norm_deriv_right_le` on `[0, t]`, and on `[0, -t]` applied to
`s |-> ||w(-s)||^2_{L^2}`. The reflected curve obeys the same inequality because
`abs_re_coeffPairing_regProfileRhsZero_le` bounds the **modulus** of the derivative, so the
backward half costs one reflection and no new estimate.

## Compatibility notes

- **The rate depends on the horizon, and the source's does not.** See the `alignment:` divergence
  above. It is recorded because it is a genuine difference between the two constants, not because
  it changes any conclusion of the packet: item 10 evaluates everything at the single horizon
  `T = sigma` it is already graded by (GATE P20-A branch (A-i)).
- **Stated on the open window.** Item 8's `HasDerivAt` needs a two-sided neighbourhood, so nothing
  is claimed at `t = +-sigma`. That costs the packet nothing:
  `Limit.envBound_of_envBound_interior` carries item 10's conclusion — an envelope bound, not an
  `L^2` bound — across to the closed window, and the `L^2` bound itself is never needed there.
- `MATH-P20-barrier-q0-threshold` **binds** this module through items 1, 4 and 8.
- `MATH-P08-Wreal` is consumed here through item 7; the register's count of its consumers is
  restated in the same commit.

## Downstream users

`Limit/Existence/Barrier/EnvGrowth.lean` (item 10), which substitutes this bound into item 4's
affine closure constant to make the envelope inequality linear.

## Deferred tasks

- `DEC-P20-barrier-local-boundedness` — the envelope hypothesis `henv` is the slot the landed
  `hbarrier` does not supply.
- `MATH-P20-barrier-q0-threshold` — binds here.
- `MATH-P08-Wreal` — still not added to `ass:P00-potential`; carried as an explicit hypothesis.
