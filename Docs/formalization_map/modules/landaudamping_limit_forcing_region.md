---
module_path: LandauDamping/Limit/Forcing/Region.lean
import_path: LandauDamping.Limit.Forcing.Region
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-regions
    declaration: norm_commCoeff_symbolB_term_le_three
    status: partial
    divergence: "The label's two regions recombined into a single region-free majorant whose
      right-hand side is a sum of THREE products, each a lattice factor times a shifted datum --
      a shape the source never states, because its two regions land in different trilinear norms
      and it never rejoins them. Recorded differences from the label's own estimates. (i) This is
      the POINTWISE content, one term of the lattice series of `Limit.commCoeffW (symbolB P t) t E
      w`, before any summation or integration; the labels `lem:P08-T2` and `lem:P08-T4` are those
      integrands already summed twice, integrated in `eta` and estimated in the trilinear norms.
      (ii) The time factor is `1 + |t|` where the source writes `<t>` (planner finding M1,
      inherited from `Limit.norm_dtSymbol_le`). (iii) The constant `K(P) = max((8/7)(9/8)
      C_(s,sigma), 9^(sigma+2))` is this packet's. (iv) The source's `<t>^(-kappa)` refunds are not
      here at all -- they are properties of the summed estimate and live in
      `Limit/Forcing/Lattice.lean`. What is NOT weakened: the three-way split is exactly the
      source's own routing of `lem:P08-T4`'s `Xi` into an energy summand and a dissipation summand
      plus `lem:P08-T2`'s outer-symbol piece, and the `<X>^(s/2)` sits at the OUTER frequency
      exactly as `lem:P08-split-s` puts it. Since GATE P22-A the third piece is at lattice order
      `sigma + 1` with an order-`1` datum rather than lattice order `sigma + 2` with an order-`0`
      one, which is `lem:P08-T2`'s own placement of `lem:P08-Dt` at the SHIFTED frequency
      (`Nonlinear.dtSymbol_shift`), and Region I's `B(t;Y)` half is `lem:P08-T3` merged into the
      first piece -- both strictly closer to the source than P21's shape
      (`DEC-P22-density-order`)."
  - label: lem:P08-split-s
    declaration: mixedBracket_rpow_mul_norm_gevreyMul
    status: proved
tags:
  - landau-damping
  - p21
  - p08
  - commutator
  - gevrey
  - symbolB
  - region-split
  - coefficient-carrier
  - forcing
---

# `LandauDamping/Limit/Forcing/Region.lean`

P21 Part B, branch (beta): the commutator majorant in the **shape the assembly consumes** — a
single region-free bound whose right-hand side is a sum of three products, each a lattice factor
times a shifted datum field, with the case split on `eq:P08-regions` performed inside the proof.

## Main definitions

- `gevreyMul` — the datum weighted by the mixed Sobolev-Gevrey symbol of order `r`; `r = sigma+1`
  is the energy carrier `B w`, `r = sigma+1+s/2` the dissipation carrier `<grad>^(s/2) B w`, and
  `r = 1` the factor `<.> e^(lam<.>^s) w` that Region I's datum is.
- `commPieceConst` — the majorant's constant, `max((8/7) commSymbolBConst, 9^(sigma+2))`.

## Main theorems

- `norm_gevreyMul` — the weight pulls out of the norm.
- `gevreyMul_sigma_eq` — the energy carrier IS `Limit.weightMulCoeff (symbolB P t)`.
- `mixedBracket_rpow_mul_norm_gevreyMul` — `<X>^(s/2) ||B w|| = ||<grad>^(s/2) B w||`, the
  half-split of `Main/Functionals.lean`'s `sobolevGevreyWeight_half_split` on this carrier.
- `commPieceConst_pos`, `commPieceConst_nonneg` — the majorant constant is positive, hence
  nonnegative.
- `commSymbolBConst_le_commPieceConst`, `commSymbolBConst_mul_le_commPieceConst`, `nine_le_commPieceConst`, `nine_rpow_le_commPieceConst`, `nine_rpow_sigma_add_one_le_commPieceConst` — the comparisons the two regions need: Region II's own constant (bare, and against the `8/7` padding factor) and Region I's `9`, `9^(sigma+1)` and `9^(sigma+2)`.
- `norm_commCoeff_symbolB_term_le_three` — **the region-free three-piece pointwise majorant**.

## Mathematical role

Each of the three pieces has a different destination in `eq:P08-main`, and the destinations are
what force the shape:

1. `L_1 * ||B w(Y)||` — the datum in the energy norm at lattice order **1**, where the density
   weight's surplus survives and `Limit.latticeFactorL1_le` produces `<t>^(q-sigma+1)`, decaying.
   Region I's `B(t;Y)` half (`lem:P08-T3`) lands here too.
2. `L_1 * lam(t) <X>^(s/2) * ||<grad>^(s/2) B w(Y)||` — the **dissipation** piece. The `<X>^(s/2)`
   sits at the outer frequency on purpose: paired against `B w(X)` it produces
   `||<grad>^(s/2) B w||^2 = D(t)`. It is `lem:P08-split-s`
   (`Nonlinear.mixedBracket_rpow_split_regionII`), available **only in Region II**, that puts it
   there. This is the only summand carrying `lam(t)` and the only one whose time factor must decay.
3. `L_(sigma+1) * ||<.> e^(lam(t)<.>^s) w(Y)||` — Region I's outer-symbol piece (`lem:P08-T2`),
   with `B(t;X)` absorbed onto the lattice side by `lem:P08-regionI` and the streaming symbol
   measured at the SHIFTED frequency so that its power joins the datum. The datum keeps `sigma`
   unused polynomial powers, which is exactly what pays for the `l^1_k` embedding
   `Limit.l1L2Norm_gevreyMul_one_le` downstream (`q <= sigma`).

## Compatibility notes

- **MEASURED FINDING, and it reverses a judgement recorded in a sibling module.**
  `Limit.norm_commCoeff_symbolB_lattice_term_le_dichotomy` and
  `Limit.norm_commCoeff_symbolB_lattice_term_le_lowHigh` (`Forcing/CommutatorBound.lean`, Bbeta7)
  are **not usable by the assembly**, and neither is any region-free majorant of their shape. Both
  put the whole factor `B(t;Z)` on the lattice side while keeping the datum at `B w(Y)`, i.e. they
  combine shape 3's lattice order with shape 1's datum. That is dead on both counts:
  the surplus the `<t>^(-kappa)` refund needs is spent, so `forcingPre`'s dissipation coefficient
  is unattainable **at any constant**; and the datum has no unused weight, so the `l^1_k` embedding
  would demand `gamma_W > 1 + d/2` instead of `ass:P08-W`'s `gamma_W >= 1`, excluding the Coulomb
  case `W(k) ~ |k|^(-2)`. `CommutatorBound.lean`'s docstring argues the opposite ("there is no such
  surplus on this carrier"); that argument is about the *pairing* weight, whereas the `<l>^q`
  Cauchy-Schwarz weight can be placed on the datum precisely because the datum's Gevrey factor has
  powers to spare. Region I is therefore re-derived here along the **source's own** route
  (`Nonlinear.regionI_sobolevGevreyWeight_le` + `lem:P08-T2`/`lem:P08-T3`), which is the route
  `CommutatorBound.lean` records as the one it deliberately did not take.
- **Where the streaming symbol is measured is load-bearing, and GATE P22-A moved it.** In Region
  I's `B(t;X)` half P21 used `||p_j(X)|| <= (1+|t|)<X> <= 9(1+|t|)<Z>`, pushing the power onto the
  lattice. Against an order-`sigma` density that leaves `<l>^(2-gamma_W)` after
  `lem:P08-fielddens`, which needs `gamma_W >= 2`. The source's `lem:P08-Dt` bounds the same symbol
  by `<t><Y>` instead, which is available here because `Nonlinear.dtSymbol_shift` says the symbol
  of `D_t` at `Y` equals the symbol at `X`; the power then lands on the datum and the leftover is
  `<l>^(1-gamma_W)` again. This is the one place where GATE P22-A's repair changed a proof rather
  than an exponent.
- **Region II is reused, not re-derived.** `Limit.norm_commCoeff_symbolB_lattice_term_le` (Bbeta6)
  is already in the right shape — its lattice factor is `<Z>^1` — and this module only splits its
  `lam(t)<Y>^s + 1` factor into the two carriers and pads its exponential rate `c_0 = s 8^(s-1)`
  up to `lam(t)`.
- **No file outside `Limit/Forcing/` was edited.** `Forcing/CommutatorBound.lean`,
  `Gevrey/Nonlinear/Regions.lean` and `Forcing/Commutator.lean` are consumed as they stand — in
  particular `Limit.norm_commCoeff_symbolB_lattice_term_le` (Region II) needed no change under
  GATE P22-A.

## Page status

`production`. The theorem has **no hypotheses at all** beyond the ambient parameters: the region
split is internal, and every side condition (`0 <= sigma`, `0 < s <= 1`, `0 <= lam(t)`) is derived
from the `LDParameters` hierarchy. The single `partial` row is a SCOPE divergence (a pointwise step
rather than a summed estimate) plus this packet's constant, not conditionality.

## Downstream users

`Limit/Forcing/Assembly.lean`.

## Deferred tasks

None. The sharp per-region forms remain available in `Forcing/CommutatorBound.lean` for any
consumer whose destination differs.
