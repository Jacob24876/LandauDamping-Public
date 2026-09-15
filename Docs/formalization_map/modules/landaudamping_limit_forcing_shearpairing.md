---
module_path: LandauDamping/Limit/Forcing/ShearPairing.lean
import_path: LandauDamping.Limit.Forcing.ShearPairing
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-T0
    declaration: norm_symbolB_shearMul_term_le_two
    status: partial
    divergence: "The pointwise step of the label only -- one lattice term of the shear, before any
      summation over `l`, any integration in `eta` and any trilinear norm -- with a bounded outer
      multiplier `mu` in place of the source's implicit `1`, and with the two region constants
      `9^(sigma+1)` and `(9/8)^(sigma+1)` written separately rather than merged into
      `eq:P08-M`'s `P`."
  - label: eq:P08-T0
    declaration: ofReal_abs_re_shearMul_pairing_le
    status: partial
    divergence: "THE LEFT-HAND SIDE IS SMALLER THAN THE LABEL'S. `eq:P08-T0` bounds the triple
      sum-integral of ABSOLUTE VALUES, `Sum_k Sum_l int B|h_1| . B|E| . |h_2|`; this declaration
      bounds `|Re coeffPairing(.,.)|`, which that quantity dominates. So the Lean is a CONSEQUENCE
      of the label applied to the pairing, not the label itself -- weaker as a bound, and exactly
      what the consumers need, since the exact cancellation this chain runs on is an identity of
      real parts. Beyond that the identity is the label's, but it is stated under three analytic
      licences the source's standing `L^2` hypotheses supply without stating -- `hrho` (square-summability of
      the weighted density family off the zero mode), the two fibrewise measurability clauses, and
      `habs`, the absolute convergence of the mode series, without which `Limit.coeffPairing` is
      Mathlib's junk value `0` and the bound would be false rather than vacuous. The constant is
      this project's rather than `eq:P08-M`'s `P = sqrt 2 . S_q . C_W . (9^(sigma+1) +
      (9/8)^(sigma+1))`: it reads `K . shearPieceConst . latticeFieldConst d C_W gamma . S_q . <t>
      . R`, where `latticeFieldConst = d . C_W . 2^(gamma/2)` carries the component sum and the
      punctured-lattice comparison that the source's vector notation hides, and the `sqrt 2` is
      never spent because this shape has no streaming symbol to trade `1 + |t|` against. The label
      is stated at `t >= 0` and over the punctured lattice; this holds at every real `t` and over
      the full lattice, the two lattice sums being EQUAL because `Limit.bareFieldCoeff` vanishes at
      `l = 0` (`DEC-P21-zero-mode`)."
  - label: eq:P08-T0
    declaration: abs_re_shearMul_pairing_le
    status: partial
    divergence: "The `R`-valued descent of `ofReal_abs_re_shearMul_pairing_le`; it inherits that
      declaration's licences and constant, and adds two finiteness side conditions `hfinx`/`hfiny`
      -- which are the label's own standing hypothesis `||B h_i|| < infinity`, made explicit
      because `gevreyNormB` is a `Real.sqrt` of a `toReal` and collapses to the junk value `0` on
      the infinite branch, so the inequality would be false rather than vacuous without them."
tags:
  - landau-damping
  - p22
  - p08
  - shear
  - pairing
  - ennreal
  - coefficient-carrier
  - forcing
---

# `LandauDamping/Limit/Forcing/ShearPairing.lean`

P22 moment-cancellation Layer B: `lem:P08-T0` on the coefficient carrier — the one estimate that
prices all three error families of `prop:P08-decomp`.

## Main definitions

- `shearMulCoeff` — the shear of `y` against a field row `E`, carried by an **outer-frequency**
  multiplier `mu`: `(E *_t mu.y)(k,eta) = sum_l sum_j E(l)_j mu(k,eta)_j y(k-l, eta-tl)`. A `tsum`,
  hence total.
- `shearPieceConst` — the **region** half of `eq:P08-M`'s constant `P`, namely
  `9^(sigma+1) + (9/8)^(sigma+1)`.

## Main theorems

- `shearMulCoeff_apply`, `shearPieceConst_pos`, `shearPieceConst_nonneg` — unfolding and
  positivity.
- `norm_symbolB_shearMul_term_le_two` — the **pointwise two-piece majorant**, region-free: the
  case split on `<Z> <= (1/8)<Y>` happens inside the proof, each region supplies one summand and
  the other is dropped by nonnegativity.
- `ofReal_abs_re_shearMul_pairing_le` — `eq:P08-T0` in `[0,oo]`.
- `abs_re_shearMul_pairing_le` — the same in `R`, against `gevreyNormB` and `Limit.traceRof`.
- `shearMulCoeff_dtSymbol_eq_shearDot_dtMul` — the bridge that lets P21's Bbeta5 (stated at a
  `Limit.shearDot`) be quoted against a `shearMulCoeff`.

## Mathematical role

`prop:P08-decomp` leaves three error families beside the exact cancellation, and the blueprint's
table shows that all five shapes that occur are the **same** pairing with different `x`, `y` and
`mu` substituted. This module proves that pairing once. It is the landed pair
`Limit.norm_commCoeff_symbolB_term_le_three` + `Limit.ofReal_abs_re_comm_pairing_le` with the
commutator difference `B(X) - B(Y)` replaced by the bare `B(X)`, and therefore with the dissipation
summand deleted: nothing here produces a `lam(t)<Y>^s` factor, so `lem:P08-split-s` never fires and
only two of the three destinations occur.

The two pieces are Region I (`lem:P08-regionI` absorbs `B(X)` onto the lattice at order `sigma+1`;
datum bare Gevrey `gevreyMul P t 0 y`; `l^2` lattice sum through `Limit.latticeFactorL2_le`; the
datum's `sigma+1` unused polynomial powers pay for the `l^1_k` embedding
`Limit.l1L2Norm_gevreyMul_zero_le`) and Region II (`lem:P08-regionII` gives
`B(X) <= (9/8)^(sigma+1) e^(lam<Z>^s) B(Y)`; datum the energy carrier `B y`; `l^1` lattice sum
through `Limit.latticeFactorL1_le`, whose surplus `<t>^(q-sigma+1) <= 1` is discarded).

## Compatibility notes

- **The region split cannot be skipped, and that was checked rather than assumed.** The region-free
  `LandauDamping.symbolB_prod_le_of_bare` pairs a lattice factor at order `sigma+1` with a datum at
  order `sigma+1`, so the `l^1_k` embedding would demand `q <= 0`; equivalently the `l^1` lattice
  sum would need `gamma_W > 1 + d/2`, excluding Coulomb. That is
  `DEC-P21-region-dichotomy-unusable`.
- **`mu` is evaluated at the OUTER frequency `(k, eta)`.** That is where `eq:P08-Sindef` and
  `eq:P08-Soutdef` put the mismatch symbol `pi_gamma`, and it is legitimate for the streaming
  symbol too because `D_t`'s symbol is `l`-independent — `shearMulCoeff_dtSymbol_eq_shearDot_dtMul`
  is that bridge and is what keeps P21's Bbeta5 quotable here.
- **`shearPieceConst` is NOT `Nonlinear.Pconst`.** It is the parenthesis of `eq:P08-M`'s
  `P = sqrt 2 . S_q . C_W . (9^(sigma+1) + (9/8)^(sigma+1))` alone; `C_W` arrives through
  `Limit.latticeFieldConst`, `S_q` through `Nonlinear.Sq`, and the `sqrt 2` is never spent because
  this shape carries no streaming symbol of its own.
- **The blueprint's import list was short by one** and is corrected here: items B4/B5 consume five
  declarations from `Limit/Forcing/Pairing.lean`, which imports all three of the listed modules
  transitively, so the single `import LandauDamping.Limit.Forcing.Pairing` replaces the list.

## Page status

`production`. Zero `sorry`, zero custom axioms. `norm_symbolB_shearMul_term_le_two` has no
hypothesis beyond `0 <= K` and `||mu|| <= K`; every parameter side condition (`0 <= sigma`,
`0 < s <= 1`, `0 <= lam(t)`, `q + 0 <= sigma + 1`) is derived from the `LDParameters` hierarchy
rather than assumed. The licences of B4/B5 are the standing analytic ones of this layer, recorded
in the three `partial` rows.

## Downstream users

Layers C and D of `_formalization/p22_moment_cancellation.blueprint.md`
(`Limit/Forcing/{QuadDecomp,QuadMain}.lean`): `abs_re_shearMul_pairing_le` prices each of the five
rows of the blueprint's error table, and `shearMulCoeff_dtSymbol_eq_shearDot_dtMul` is what item C8
uses to reach `Limit.re_inner_symbolB_shear_eq_re_inner_comm`.

## Deferred tasks

None.
