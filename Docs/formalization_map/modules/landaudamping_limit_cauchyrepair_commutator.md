---
module_path: LandauDamping/Limit/CauchyRepair/Commutator.lean
import_path: LandauDamping.Limit.CauchyRepair.Commutator
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: partial
source: p15a-cauchy-repair
alignment:
  - label: lem:P15a-commutator
    declaration: commCoeff_sobolevNormQ_le
    status: partial
    divergence: "Two departures from the source's display, neither weakening the conclusion. (i) The
      coefficient is measured by the weighted MODE SUM `sum_l <l,tl>^{q+1} ||E-hat(l)||` rather than
      by `||Phi||_{W^{q+1,infinity}}`. The source justifies its own hypothesis by 'an
      `L^infinity`-with-enough-derivatives function has an `L^1` weighted Fourier transform ... the
      mechanism of `lem:P15-field` Steps 1-2 run in reverse', and that mechanism needs
      `Phi in L^2_{z,v}`, which no nonzero free-transport pullback field is: `Phi-hat` is the
      lattice-supported measure `sum_l E-hat(l) delta_{eta=tl}`, not an `L^1` function, and
      `lem:P15-field` runs mode-sum -> sup and cannot be reversed. The mode sum is what this
      repository supplies eps-uniformly at every finite order and is strictly easier to discharge.
      (ii) The constant carries the factor `(1+t)(sqrt 2 <t>)^{q+1}`, which the source's
      `|p(xi)| <= <xi>` and its `q,d`-only constant drop: the streaming symbol is `i(eta - tk)`, so
      with `Phi` and `w` fixed the left side grows in `t` while a `t`-free right side does not, and
      the source's display is FALSE for `t > 0`. Blueprint findings M2 and M1; register entry
      `MATH-P15a-commutator-modesum`. Harmless downstream, since `prop:P15a-cauchy-repaired` already
      lets its constant depend on `T`."
  - label: eq:P15a-commutator-bound
    declaration: commCoeff_sobolevNormQ_le
    status: partial
    divergence: "This is the declaration that PROVES the displayed bound; the two rows on
      `Limit/CauchyRepair/Symbol.lean` (`abs_jbr_rpow_sub_le`, `norm_dtSymbol_le`) are its two
      ingredients, not the bound itself. Same two divergences as the `lem:P15a-commutator` row: the
      weighted mode sum in place of `||Phi||_{W^{q+1,infinity}}` (finding M2) and the
      `(1+t)(sqrt 2 <t>)^{q+1}` factor the source drops (finding M1). One further disclosure that is
      a STRENGTHENING rather than a weakening: the blueprint displays `(1+t)^2` and the derivation
      gives `(1+t)^1`, which is what is stated. The left-hand order is `0` -- a bare `L^2` norm --
      because the weight difference `<k,eta>^{q_0} - <k-l,eta-t.l>^{q_0}` already sits inside
      `commCoeff`; the `q_0` on the right is the order of the datum."
  - label: eq:P15a-commutator-bound
    declaration: xlowNorm_commCoeff_le
    status: partial
    divergence: "The blueprint's item 26 reads 'item 25 summed over the moment FAMILY, via items 8
      and 9'. What is landed is the plain `alpha`-indexed `Finset` sum over
      `multiIndexLeDeg d (floor m)` of `commCoeff_sobolevNormQ_le` applied to an ARBITRARY indexed
      family. Moment-class membership of `alpha |-> C-hat[a_alpha]` is not asserted -- a consumer
      needing it must invoke `isVelocityMomentFamily_shearDot` and inherit its `hcomm` license
      (`MATH-P10-shear-momentderiv`) -- and the `D_t`-vs-`v^alpha` Leibniz remainder of blueprint
      item 9 is NOT LANDED at all (`MATH-P15a-moment-leibniz`), so the `D_t`-composed form flag `F1`
      asks for is not covered. The estimate itself is item 25's, verbatim, uniformly in `alpha`;
      item 25's own divergence is recorded on item 25 and not restated here. Note also that the
      left-hand side is `xlowNorm P 0`, a sum of BARE `L^2` norms, for the same reason item 25's
      order is `0`."
  - label: lem:P15a-commutator
    declaration: commCoeff_bound_at_background
    status: partial
    divergence: "The applied form is `cor:P15-field-appl`(a) 'extended to general `N`' composed with
      `commCoeff_sobolevNormQ_le`, and it is narrower than the source's in three recorded ways.
      (i) `hN : (N : R) = q_0 + 1` restricts it to INTEGER `q_0`. `bareFieldCoeff_mode_sum_le`
      weights its mode sum by `<k>^{(N : R)}` with `N : N`, while item 25 needs the real exponent
      `q_0 + 1`; carrying `hN` rather than casting keeps the two exponents the same real number with
      no coercion fudged. Not a restriction in practice -- the canonical admissible choice
      `q_0 := d + 1` (`q0Admissible_dPlusOne`) satisfies it at `N := d + 2`. (ii) `hside`, the
      finiteness side condition `d/2 < P_w + gamma_W - N`, is an explicit hypothesis with `P_w` left
      free. The blueprint's sketch asserts it is 'free from `q_0 < sigma+1` and `hsigma`' at
      `P_w := sigma + 1`; it is NOT -- at those values it reads `d/2 < sigma + gamma_W - q_0`, and
      `q0Admissible` bounds `q_0 < sigma + 1` without bounding `sigma - q_0`. It is satisfiable with
      no constraint on `q_0` (e.g. `P_w := N + d`), and at `P_w := sigma + 1` it holds whenever
      `q_0 < sigma + gamma_W - d/2`. (iii) `hq : d < 2 * Nat.floor P.m` is the landed integer idiom
      for `ass:P01-params`'s `m > d/2` and does not follow from `LDParameters.hm`, for the reason
      recorded on `bareFieldCoeff_l1_le_xlowNorm`. Item 25's divergence is inherited and recorded
      there. The constant depends on `(d, floor m, q_0, N, P_w, C_W, gamma_W)` and on NOTHING else --
      not on `eps`, not on `T` -- and the `t`-dependence `(1+t)(sqrt 2 <t>)^{q_0+1}` is sharper than
      the blueprint's displayed `(1+t)^{q_0+3}`."
tags:
  - landau-damping
  - p15a
  - commutator
  - mode-sum
---

# `LandauDamping/Limit/CauchyRepair/Commutator.lean`

P15a Layer G: the **repaired** commutator bound `lem:P15a-commutator` / `eq:P15a-commutator-bound`,
on the coefficient carrier —

    ||C-hat[w]||_{L^2} <= C(q_0)(1+t)(sqrt 2 <t>)^{q_0+1}(sum_l <l>^{q_0+1} sum_j ||E(l)_j||)
                             ||w||_{H^{q_0}} ,

where `C-hat[w] = commCoeff q_0 t E w` is `CauchyRepair/Shear.lean`'s commutator coefficient. This
is the packet's repair of sub-gap (a): one derivative is gained by the commutator and one spent by
`D_t`, net zero.

## Main definitions

- `commConst` — the commutator constant `C(q_0) = q_0 2^{q_0-1}(2^{q_0+1} + 2)` (all `Real.rpow`).
  The factors are the mean-value derivative `q_0` and its doubling from
  `abs_mixedBracket_rpow_sub_shear_le`, then the four-term collapse `2^{q_0} + 2^{q_0} + 1 + 1` of
  step 1. It depends on `q_0` alone — not on `d`, `t`, the field, or `eps`.

## Main theorems

- `commConst_def`, `commConst_pos`, `commConst_nonneg` — the constant's algebra.
- `one_le_shearFactor` — `1 <= sqrt 2 <t> <l>`, from `1 <= sqrt 2`, `one_le_jbr`,
  `one_le_latticeBracket`. This is what lets step 1's collapse absorb a bare `Z_l` and a bare
  `Z_l^2` into the single power `Z_l^{q_0}`.
- `comm_scalar_bound` — **step 1 as pure real arithmetic**, on abstract reals with no frequency, no
  shear and no `d`: given `A, B, Z >= 1`, `1 <= q_0`, the mean-value bound on `S`, the Peetre split
  `A^{q_0} <= 2^{q_0}(Z^{q_0} + B^{q_0})` and the triangle inequality `A <= Z + B`, one gets
  `A . S <= C(q_0) Z^{q_0+1} B^{q_0}`. Isolating it keeps the geometric inputs at the caller.
- `mixedBracket_mul_abs_rpow_sub_le` — step 1 at the shear geometry:
  `<k,eta> . |<k,eta>^{q_0} - <k-l,eta-t.l>^{q_0}| <= C(q_0)(sqrt 2 <t> <l>)^{q_0+1}
  <k-l,eta-t.l>^{q_0}`. The right-hand side is a **pure lattice factor** times the *shifted* weight,
  so the `l`-sum that follows is a genuine `l^1`-convolution.
- `norm_commCoeff_lattice_term_le` — **step 2, the pointwise majorant**, termwise in `l`, with
  `Psi = <.>^{q_0} w-hat` absorbing the shifted weight. The `j`-sum costs only
  `sum_j ||E(l)_j||`, since `norm_dtSymbol_le` is uniform in `j`: no `sqrt d` and no `d`-dependent
  constant. The `t`-factor `(sqrt 2 <t>)^{q_0+1}` and the lattice factor `<l>^{q_0+1}` are
  **separated**, which is why `CauchyRepair/Symbol.lean` does the on-line conversion once.
- `sobolevNormQ_zero_le_of_shearConv_majorant` — **step 3, the `l^2_k L^2_eta` assembly**,
  abstracted: a field dominated pointwise by a sheared `l^1`-convolution of the weighted datum has
  `L^2` norm at most the `l^1` mass times the datum's `H^{q_0}` norm. This is the landed
  `Nonlinear.ennMixedL2_enorm_shearConv_le` plus both directions of `CauchyRepair/NormBridge.lean`.
- `commCoeff_sobolevNormQ_le` — **blueprint item 25, the headline estimate.** See the two divergence
  rows.
- `xlowNorm_commCoeff_le` — blueprint item 26, item 25 summed over `|alpha| <= floor m`. See its
  divergence row: it is the `alpha`-wise sum, not a statement about the moment class.
- `commCoeff_bound_at_background` — blueprint item 27, item 25 with the lattice coefficients taken to
  be the bare field coefficients of the background potential, the weighted mode sum discharged by
  `bareFieldCoeff_mode_sum_le` at `N := q_0 + 1`. See its divergence row for the three disclosures
  (integer `q_0`, explicit `hside`, and `hq`).

## Mathematical role

`find:I`'s repair has two halves. `CauchyRepair/Cancellation.lean` proves the top-order self-paired
term is **exactly zero**, so the only surviving quantity in `prop:P15a-cauchy-repaired`'s transport
term is the commutator; this file bounds it. Together they close sub-gap (a) of
`MATH-P15-cauchy-derivloss` as an *estimate* — what remains of that entry is the Grönwall assembly,
blocked by `MATH-P10-regprofile`.

The mechanism is one line on this carrier: `D_t`'s symbol `i(eta - tk)` is invariant under the shear
shift, and `<grad>^{q_0}` is a multiplier, so `C[w] = D_t([<grad>^{q_0}, Phi .]w)` — one derivative
gained, one spent. The estimate is then a mean-value bound on one explicit weight and a sheared
Minkowski inequality. **No Kato–Ponce or fractional-Leibniz estimate is used or needed**, which is
`rem:P15a-not-KP`'s operative content, and the Kato–Ponce clause of `MATH-P15-cauchy-derivloss`'s
trigger should be withdrawn rather than left unfired.

## Downstream users

Blueprint item 29 (`lin_xlowNorm_le`, the `Lin(t)[h]` bound), which composes item 12's exact
cancellation with items 26 and 27, and through it `prop:P15a-cauchy-repaired` and
`thm:P15a-uniqueness` — P15a Layer H, which waits on `MATH-P10-regprofile`.

## Compatibility notes

- **The left-hand order is `0`, not `q_0`, everywhere in this file.** `commCoeff` already carries the
  weight difference `<k,eta>^{q_0} - <k-l,eta-t.l>^{q_0}` inside itself — it is the coefficient field
  of `D_t . [<grad>^{q_0}, Phi .]w`, whose `L^2` norm is the *unweighted* one. Nothing here measures
  `commCoeff` at order `q_0`.
- **`1 <= q_0` is derived, not assumed**: `q0Admissible` gives `(d : R) < q_0` and
  `LDParameters.hd` gives `1 <= d`. The blueprint's displayed `hq1 : 1 <= q_0` therefore does not
  appear in the landed signatures.
- **`ht : 0 <= t` is used only to read `1 + |t|` as `1 + t`.** Everything upstream of
  `commCoeff_sobolevNormQ_le` — including `mixedBracket_mul_abs_rpow_sub_le` and
  `norm_commCoeff_lattice_term_le` — holds for every real `t` with `1 + |t|`.
- **All of the work is in `ℝ≥0∞`**, per `CauchyRepair/NormBridge.lean`'s module docstring, and the
  descent to `sobolevNormQ` happens exactly once, at the end of each item. `enorm_tsum_le_tsum_enorm`
  needs no summability, so forming the majorant of the lattice series costs no side condition.
- **The `t`-power is sharper than the blueprint's display**, in two places: item 25 gives `(1+t)^1`
  where the blueprint writes `(1+t)^2`, and item 27's `(1+t)(sqrt 2 <t>)^{q_0+1}` is below the
  blueprint's `(1+t)^{q_0+3}`. Both follow from the landed forms since `1 <= 1 + t` for `t >= 0`, so
  nothing downstream is weakened by using the blueprint's display instead.
- **Naming.** `mixedBracket_mul_abs_rpow_sub_le` does not name the `jbr t` factor that its
  right-hand side carries, and the blueprint-level name for the same shear conversion,
  `mixedBracket_onLine_le_sqrt_two_latticeBracket`, has the same omission. Recorded rather than
  renamed: both are used only inside this file and `Symbol.lean`, and a rename would touch the
  landed `Symbol.lean` page for no mathematical gain.
- Items 25–27 do **not** assert `!= top` for `commCoeff` in their own conclusions. Harmless while the
  consumer is Layer H's Grönwall, and the first thing to revisit when Layer H is written.
- Nothing here is promotion-shaped: `commCoeff`, `bareFieldCoeff` and `q0Admissible` are all
  Landau-damping objects, so `PROM-P15a-shear` does not reach this file.

## Deferred tasks

- `MATH-P15a-commutator-modesum` records the two source-level departures (M1, M2) that items 25 and
  27 are stated around. Its trigger is a consumer holding only a `W^{N,infinity}` bound: the
  `W^{N,infinity}` -> weighted-mode-sum bridge exists in neither repository.
- Blueprint item 9 (`shearDot_dt_moment`) is unlanded (`MATH-P15a-moment-leibniz`), so
  `xlowNorm_commCoeff_le` is the `alpha`-sum rather than the `D_t`-composed moment-family statement,
  and **flag `F1` is not discharged**.
- `commCoeff_bound_at_background`'s `hside` is left as a hypothesis with `P_w` free. Deriving it at
  the intended `P_w := sigma + 1` needs `q_0 < sigma + gamma_W - d/2`, which is a strictly stronger
  admissibility than `q0Admissible`; if Layer H wants it discharged rather than carried, that is the
  inequality to add to `q0Admissible` — not a proof to find.
</content>
