---
module_path: LandauDamping/Limit/Existence/Barrier/Cancellation.lean
import_path: LandauDamping.Limit.Existence.Barrier.Cancellation
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p00-reg-vp-gwp
alignment:
  - label: lem:P04-S-basic
    source: p04-regularizer-s-j
    declaration: coeffPairing_Seps_symm
    status: partial
    divergence: "The first of the label's SIX displayed conclusions only, on the coefficient
      carrier. The label was resolved against its own tex (the P04 pedantic packet, lines 96-113,
      in the sibling `TestProject` checkout that `LANDAU_TEX_ROOT` points at) and not against P00's
      paraphrase of it at `:64`. It displays `S_eps^* = S_eps`, then `S_eps A = A S_eps`, `S_eps B = B S_eps` and
      `S_eps D_t = D_t S_eps` (all three instances of one commutation-with-any-Fourier-multiplier
      argument), then the two contraction bounds `||S_eps h||_{A(t)} <= ||h||_{A(t)}` and
      `||S_eps h||_{B(t)} <= ||h||_{B(t)}`. What is formalized here is the self-adjointness
      conclusion alone -- the one `lem:P00-L2` actually spends, at `:362` -- and it is stated as the
      pairing identity for `Limit.coeffPairing` rather than as an operator adjoint identity on
      `L^2(T^d x R^d)`. That last is NOT a divergence in the argument: the source's own proof
      applies Plancherel and then moves the real symbol between the two coefficient factors, so the
      Lean statement is exactly the line the source's proof turns on, minus the Plancherel constant
      `c_d`, which appears on both sides of the source's display and cancels. Stronger than the label
      in one respect: no `L^2` membership, measurability or integrability is assumed anywhere, the
      two integrands being equal as functions, so the identity holds even on the branch where both
      `tsum`s take Mathlib's junk value. Note also the sesquilinearity convention -- the source
      conjugates its SECOND slot and `Limit.coeffPairing` its first, which is immaterial precisely
      because the symbol is real. The blueprint printed `faithfulness: exact` for this item; that
      verdict is corrected here, and the correction is the conclusion count, not the mathematics."
tags:
  - landau-damping
  - p20
  - barrier
  - self-adjointness
  - conjugate-symmetry
  - fourier-multiplier
---

# `LandauDamping/Limit/Existence/Barrier/Cancellation.lean`

P20 barrier, items 5-6: **the two symmetries `eq:P00-L2-identity` runs on.**

The `L^2` identity of `lem:P00-L2` — that the quadratic term of `eq:reg-profile` contributes nothing
to `d/dt ||f_eps||^2_{L^2}` — is bought with exactly two symmetries, and this module supplies both.
They are the last purely algebraic ingredients of the barrier; everything after them (item 7 onward)
is analysis.

## Main theorems

- `coeffPairing_Seps_symm` — item 5, the self-adjointness clause of `lem:P04-S-basic` on the
  coefficient pairing: `<a, S_eps b> = <S_eps a, b>`, with no hypothesis of any kind.
- `fieldCoeff_conj` — item 6: the regularized field coefficient is conjugate-symmetric,
  `F_eps[c](t,-l)_j = conj(F_eps[c](t,l)_j)`, given only that `W-hat` and the datum are.

## Mathematical role

Item 5 is the move the source makes at `:362`: to reach the shear cancellation the outer `S_eps` has
to cross the pairing so that both slots read the *regularized* profile. On this carrier
`Limit.coeffPairing` conjugates its **first** slot, so the two integrands are
`conj(a).(sigma_eps.b)` and `conj(sigma_eps.a).b = conj(sigma_eps).conj(a).b`; they agree exactly at
`conj(sigma_eps) = sigma_eps`, i.e. at `Complex.conj_ofReal` applied to `FieldTrace.sepsSymbol`.
Realness of the symbol is spent there and nowhere else — a complex symbol would leave `conj sigma`
on one side and `sigma` on the other, and no modulus-level reasoning would recover the identity.

Item 6 is the realness input the cancellation needs. `Limit.re_inner_sobolev_shear_eq_re_inner_comm`
(P15a, and by the blueprint's §2 finding the whole quadratic half of `lem:P00-L2` at `q = 0`) takes
a field coefficient hypothesised to satisfy `E(-l) = conj(E(l))`; item 6 is what supplies that at the
*regularized* field, from the two source-level symmetries. It is the second live consumer of
`MATH-P08-Wreal`, as the blueprint's §7.3 point 2 predicts.

## Downstream users

Blueprint item 7 (`re_coeffPairing_regQuad_eq_zero`, `eq:P00-L2-identity`'s quadratic half), and
through it items 9-11 and the barrier headline. Nothing else yet.

## Compatibility notes

- **The blueprint's named precedent for item 5 does not transport, and the reason is structural.**
  `CylinderFourier.inner_multiplier_real_symm`
  (`Gevrey/Nonlinear/Decomposition/Extensionality.lean:216`) is the same mathematical fact, but it is
  stated on `CylinderL2 d d`, for **four** elements related in pairs by the multiplier, under
  **four** `ProfileSliceRegular` hypotheses, and it reaches the coefficient side through
  `plancherel_inner_sourceNormalized` and then cancels the resulting `(2 pi)^d` by
  `mul_left_cancel_0`. All three costs are artefacts of starting from an `L^2` class rather than
  from coefficients: `Limit.coeffPairing` **is** the `tsum`-integral by definition, so there is no
  Plancherel step and no constant, and the `w` this packet quantifies over carries no regularity
  bundle at all — GATE C(C-i) gave it only fibre continuity and interval-integrability, which is
  strictly less than `ProfileSliceRegular`. What transports is the one-line computation at the heart
  of it (`map_mul` then `Complex.conj_ofReal`), and that is what is re-run here. It is a **pattern**,
  not a lemma to invoke. This is the same class of finding as `Barrier/L2Class.lean`'s two, and it is
  recorded for the same reason.
- **`Nonlinear.conjSymmetric_Jeps` supplies item 6's change of variables outright.** The blueprint
  sketches `xi |-> -xi` in the heat convolution using `Theta_eps(-x) = Theta_eps(x)` and
  `Pi_eps(-k) = Pi_eps(k)`, and asks that the landed evenness lemmas be located: they are
  `FieldTrace.thetaepsHeat_neg` and `FieldTrace.Pieps_neg`, and the change of variables built on them
  is already landed as P08's `Nonlinear.conjSymmetric_Jeps`. So item 6 is one composition, not a
  construction. `Limit.fieldCoeff_eq_bareFieldCoeff` was likewise **checked** rather than assumed: it
  is genuinely `rfl` (`Limit/BareField.lean:74`). The cost of this reuse is one import,
  `LandauDamping.Gevrey.Nonlinear.Cancellation.Realness`, which is the only place the `Existence/`
  tree reaches into `Gevrey/Nonlinear/Cancellation/`.
- **`fieldCoeff_conj` is not a duplicate of `Nonlinear.fieldCoeff_conjSymmetric`.** Same conclusion,
  different hypotheses on the potential, and the difference is not cosmetic:
  `Nonlinear.fieldCoeff_conjSymmetric` (`lem:P08-real`(ii)) assumes `W-hat` **real**
  (`(W l).im = 0`) **and even** (`W (-l) = W l`); this assumes only the single conjugate symmetry
  `W (-l) = conj (W l)`. Real-and-even implies conjugate-symmetric and the converse is false —
  `W l = i.f(l)` with `f` real and odd is conjugate-symmetric and nowhere real — so the statement
  here is strictly stronger. It is stated in the weaker form because that is the form the P15a
  cancellation chain carries (`Limit.bareFieldCoeff_conj`), and item 7 has to feed it.
- Both statements are unconditional in the analytic sense: every `d`, every `eps` (no `0 < eps`),
  every real `t`, every coefficient field, no summability/integrability/measurability/continuity.
  For item 5 that is because the two integrands are equal *as functions*; for item 6 because the
  `xi |-> -xi` change of variables underneath it is measure preserving and therefore maps the
  non-integrable case to the non-integrable case.

## Deferred tasks

- **`coeffPairing_Seps_symm` is a promotion candidate and its register entry now names it as
  landed.** A real-symbol multiplier being self-adjoint for a `tsum`-integral pairing carries no
  Landau-damping content; `PROM-P20-barrier-atoms` was filed to carry it together with
  `Barrier/L2Class.lean`'s convergence atoms, and it joins `PROM-P08-selfadjoint`, whose
  `CylinderL2` sibling stayed behind in the P08 promotion for want of `ProfileSliceRegular` in the
  base library. This declaration has no such obstruction — it hypothesises nothing — so it is the
  cheaper of the two to move.
- The three remaining clauses of `lem:P04-S-basic` are unclaimed by any `alignment:` row. Commutation
  with a Fourier multiplier and with `D_t` is pointwise-obvious on this carrier and would be a few
  lines each; the contraction clause is `FieldTrace.sepsSymbol_le_one` plus whichever norm is meant,
  and `RegularizedVP/Concrete/Smoothing.lean` already records the constant as `1`. None is needed by
  the barrier, so none is written; the `partial` row above is what keeps that visible.
