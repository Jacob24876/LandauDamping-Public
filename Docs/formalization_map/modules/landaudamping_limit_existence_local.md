---
module_path: LandauDamping/Limit/Existence/Local.lean
import_path: LandauDamping.Limit.Existence.Local
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: prop:P00-local
    declaration: picardIterZero_diff_env
    status: partial
    divergence: "The telescope of the label's Picard-Lindelof argument, at `alpha = 0` and in the
      pointwise envelope, and **geometric rather than factorial**: `theta = L(T).r <= 1/2` gives
      `||a^{(n+1)} - a^{(n)}||_env <= C . theta^n`. The blueprint asks for `(Lt)^n/n!`; the
      factorial buys convergence for arbitrarily large horizons, which is only useful for a LINEAR
      equation, and this equation is quadratic, so the elapsed radius is already restricted by the
      ball condition. The conclusion — a Cauchy sequence on the window `[t0 - r, t0 + r]` — is
      the same."
  - label: prop:P00-local
    declaration: exists_picardSetup
    status: partial
    divergence: "Satisfiability of the hypothesis bundle, at `alpha = 0` and in the envelope: the
      label asserts local solvability for every fixed `eps > 0` and `T < infinity` with `T` running
      up to a maximal time, whereas this produces, at each fixed absolute horizon `T`, one explicit
      admissible window radius `r > 0` uniform in the base point and in the datum. No maximal
      interval and no uniqueness are claimed."
  - label: prop:P00-local
    declaration: exists_picardSetup_zero
    status: partial
    divergence: "The same inhabitation statement specialised to base time `0` with the absolute
      horizon equal to the window radius, i.e. the landed base-`0` form, recovered so that no
      existing consumer breaks. No maximal interval and no uniqueness are claimed."
tags:
  - landau-damping
  - p20
  - reg-profile
  - existence-theory
  - picard
---

# `LandauDamping/Limit/Existence/Local.lean`

P20 Layer D: the **hypothesis bundle of the `alpha = 0` Picard construction**, the class membership
of every iterate, and the geometric telescope.

## Main definitions

- `PicardSetup` — everything the contraction needs, in one object, so that the declarations below it
  carry one hypothesis instead of fifteen. Three time parameters: the base time `t0`, the **elapsed**
  window radius `r` (`hr : 0 <= r`), and the **absolute** horizon `T`, tied to the window by
  `hwin : |t0| + r <= T`. The two non-trivial fields are the last two: `hball`
  (`S_in + C_rhs(T)(S).r <= S`, the ball is preserved — a genuine restriction on `r` because
  `C_rhs` is quadratic in `S`) and `hcontr` (`L(T)(S,S).r <= 1/2`, the map is a contraction on it).
  In both, the constant sits at the absolute `T` and the factor is the elapsed `r`.
- `ballConst`, `lipConst`, `theta` — the setup's three derived constants (`PicardSetup` namespace).
  `ballConst` and `lipConst` are absolute-role (evaluated at `T`); `theta = lipConst . r` is
  elapsed-role.

## Main theorems

- `hT`, `base_mem`, `abs_le_of_mem` — the three derived facts that keep the downstream call sites
  one token long (`PicardSetup` namespace): `0 <= T` (DERIVED from `hwin` and `hr`, where the landed
  structure assumed it), the base time is in its own window, and every window time obeys the
  absolute bound.
- `mono_radius` — **a setup shrinks freely in the elapsed radius at the same absolute horizon.**
  Both smallness conditions are "absolute constant times elapsed factor" with a nonnegative
  constant, so a shorter window is admissible with no re-derivation of horizon monotonicity. This is
  what the chained-uniqueness induction uses for its last, shortened window.
- `ballConst_nonneg`, `lipConst_nonneg`, `sin_nonneg`, `sin_le`, `theta_nonneg`, `theta_le_half`, `theta_lt_one`, `one_sub_theta_pos`
  — the arithmetic of the setup (`PicardSetup` namespace).
- `picardIterZero_mem_class` — **every Picard iterate is in the class.** Induction off
  `Limit.regIterZero_duhamelMapZero`; the base case is the constant-in-time datum.
- `picardIterZero_diff_zero` — the step-`0` increment is the Duhamel integral of the vector field at
  the datum, hence bounded by `C_rhs(T) . r` in the envelope.
- `picardIterZero_diff_env` — **the geometric telescope**: the increment at step `n` is bounded by
  `C_rhs(T) . r . theta^n`.
- `exists_picardSetup` — **`PicardSetup` has inhabitants at every base time and every admissible
  datum, with a window radius `r > 0` depending only on `(eps, q0, T, C_W, S_f0, S_in)`.**
  `run_acceleration.md` section 7's requirement: the hypothesis bundle of a construction must be
  shown non-vacuous, or the construction proves nothing. The quantifier order is
  `exists r, forall t0` — never `forall t0, exists r` — matching `AGENTS.md`'s
  constants-uniform-by-type rule and `AnalysisBase.AbstractODE.UniformLocalExistence`; that
  uniformity is what a continuation induction consumes. No monotonicity step is needed, since the
  constants already sit at the fixed absolute horizon `T`, so
  `r := min 1 (min (1/(C_1+1)) (1/(2(L_1+1))))` works. **No hypothesis on the datum beyond an
  envelope bound and fibrewise continuity**, and no relation between `eps` and the datum.
  Degenerate parameters: at `T = 0` the inner quantifier is vacuous, and at `d = 0` the shear
  constants vanish and the equation is degenerate.
- `exists_picardSetup_zero` — the landed base-`0` inhabitation statement, recovered as a corollary
  so that no existing consumer breaks.

## Mathematical role

The bridge from the closure estimates to the fixed point. `exists_picardSetup` is what makes
everything downstream non-vacuous.

## Downstream users

`Limit/Existence/LocalExistence.lean`.

## Compatibility notes

- The telescope is geometric, not factorial — see the `alignment:` divergence on
  `picardIterZero_diff_env`. This is a deliberate deviation from blueprint item 26.
- **P20a Part A base-time generalization, disclosed** (`DEC-P20a-window-parameterization` branch
  (A-i), GATE P20a-B branch (B-i)). `PicardSetup` gained `t0`, `r` and `hwin`, and its `hT` field
  became a derived theorem; every statement here moved from `[-T, T]` to `[t0 - r, t0 + r]`; every
  factor that was `T` became `r` while every constant kept `T`. Landed statements are recovered
  exactly at `(t0, r, T) := (0, T, T)`, since `|0| + T <= T`. Collapsing the elapsed and absolute
  roles into one parameter would make the elapsed time inside the window as large as `2r`, confining
  the base point near `0` and buying nothing (P20a blueprint section 0.1) — so the separation is
  the substantive content, and writing `T` where `r` belongs is the one failure mode a green build
  cannot catch.

## Deferred tasks

None of its own.
