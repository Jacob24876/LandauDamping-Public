---
module_path: LandauDamping/Limit/Forcing/CommutatorBound.lean
import_path: LandauDamping.Limit.Forcing.CommutatorBound
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-regionI
    declaration: abs_symbolB_sub_le_lowHigh
    status: partial
    divergence: "The label's Region-I symbol comparison, in the form the coefficient carrier needs
      and by a different absorption. The label bounds the outer symbol by the FIELD symbol,
      `B(X) <= 9^(sigma+1) e^(lam <Y>^s) B(Z)`, which puts the Gevrey growth on the datum side and
      is then paid for out of the surplus `kappa = sigma - q` of Sobolev weight that P08's
      trilinear estimates carry. There is no such surplus here -- on this carrier the outer weight
      of the main estimate IS `B`, with no separate `<grad>^q` -- so the declaration absorbs the
      other way, onto the SHIFTED symbol, via the Gevrey triangle inequality
      `LandauDamping.symbolB_prod_le`: `|B(X) - B(Y)| <= (2^((sigma+1)/2) + 1) <Z>^(sigma+1)
      e^(lam(t)<Z>^s) B(Y)`. Three consequences, all recorded rather than hidden: the constant is
      this packet's (`2^((sigma+1)/2) + 1` in place of `9^(sigma+1)`), the statement carries NO
      region hypothesis at all (it holds at every `(k, l, eta)`, the region being needed only for
      the streaming-symbol factor), and the difference rather than the outer symbol alone is
      bounded, which is the step the label's own consumer performs separately as
      `|B(X) - B(Y)| <= B(X) + B(Y)`."
  - label: lem:P08-T4
    declaration: norm_commCoeff_symbolB_lattice_term_le
    status: partial
    divergence: "The POINTWISE step of the label's proof -- the first display, `|eta - tk| |B(X) -
      B(Y)| <= C_(s,sigma) <Z> e^(c_0 lam <Z>^s) B(Y) Xi` -- on the coefficient carrier, and not
      the label's own conclusion, which is that display already summed over the lattice twice and
      integrated in `eta` and estimated in the trilinear norms. Four recorded differences beyond
      the missing summation. (i) The statement is one term of the lattice series of
      `Limit.commCoeffW (symbolB P t) t E w`, so it carries the field row `sum_j ||E(l)_j||` and
      the shifted weighted datum `Limit.weightMulCoeff (symbolB P t) w` rather than the label's
      `A rho_eps` and `B h_2` norms; the conversion of the first to a density norm is
      `mixedBracket_onLine_mul_norm_fieldCoeff_le` and belongs to the assembly, not here. (ii) The
      time factor is `1 + |t|` where the label writes `<t>`, inherited verbatim from
      `Limit.norm_dtSymbol_le` (planner finding M1: the source's `|p(xi)| <= <xi>` drops the
      streaming symbol's `t`-dependence and is false for `t > 0`). (iii) The label's `Xi` is kept
      UNSPLIT, as the single factor `lam(t)<Y>^s + 1`; the label splits it into its two summands
      and routes them to the energy and dissipation terms separately, which is the assembly's job
      and would fix the split before the pairing is known. (iv) The constant is
      `(9/8) C_(s,sigma)` and the `9/8` is the region's own bracket comparison; the label's
      constants `sqrt 2 S_q C_W` and the `<t>^(2-kappa)` refund of `lem:P08-Zlower` are not
      reproduced, both being properties of the summed estimate."
  - label: lem:P08-T2
    declaration: norm_commCoeff_symbolB_lattice_term_le_lowHigh
    status: partial
    divergence: "One half of the pointwise content of the label, on the coefficient carrier and
      before any summation. The label is the Region-I trilinear estimate with the outer multiplier
      at `X`, i.e. the `B(t,X)` summand of `|B(X) - B(Y)| <= B(X) + B(Y)`, already summed over the
      lattice twice, integrated, and stated with the constant `9^(sigma+1) sqrt 2 S_q C_W <t>^2`
      against the density and profile norms. This declaration bounds a single lattice term of
      `Limit.commCoeffW (symbolB P t) t E w`, carries BOTH summands of the difference at once, and
      its constant `9 (2^((sigma+1)/2) + 1)` is this packet's rather than the label's -- the
      absorption route differs, per the `lem:P08-regionI` row above. Its time factor is `1 + |t|`
      where the label writes `<t>^2`, one power of which lives here and one in the field-to-density
      conversion the assembly performs. What the declaration does NOT weaken: the datum side is
      exactly `B(Y) w(Y)` with no `<Y>`-growth of any kind, so this region spends no derivative,
      and the whole price is the pure lattice factor `<Z>^(sigma+2) e^(lam(t)<Z>^s)`."
  - label: lem:P08-T3
    declaration: norm_commCoeff_symbolB_lattice_term_le_lowHigh
    status: partial
    divergence: "The other half of the same pointwise content: the label is the Region-I trilinear
      estimate with the outer multiplier at `Y`, and the step this declaration takes from it is the
      conversion of the streaming symbol to the lattice side, `|eta - tk| <= <t><Y> <= 8<t><Z>` --
      here `||p_j|| <= (1 + |t|)<X> <= 9(1 + |t|)<Z>` through the triangle inequality
      `<X> <= <Y> + <Z>` and the region hypothesis. The two labels are recorded on one declaration
      because the coefficient carrier does not separate them: with no `<grad>^q` outside `B` there
      is only one pointwise majorant to state, and it is the sum of the two labels' integrands.
      The label's `<t>^(-kappa)` refund is NOT reproduced -- it is a property of the summed estimate
      at the Sobolev surplus `kappa = sigma - q`, which this carrier does not carry -- and the
      constant is this packet's, as above."
  - label: eq:P08-regions
    declaration: norm_commCoeff_symbolB_lattice_term_le_dichotomy
    status: partial
    divergence: "The label's two regions recombined into a SINGLE region-free majorant, which the
      source never states: it splits the domain and never rejoins it, because its two region
      estimates land in different trilinear norms. Here they land in the same shape, so the union
      is available and is stated, at the cost of two lossy paddings -- `<Z> <= <Z>^(sigma+2)` with
      the exponential rate raised from `c_0 = s 8^(s-1)` to `1` in Region II, and the factor
      `1 <= lam(t)<Y>^s + 1` that Region I does not spend. The per-region statements above are the
      sharp ones and are what an assembly able to case-split should use."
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

# `LandauDamping/Limit/Forcing/CommutatorBound.lean`

P21 Part B, branch (beta), items Bbeta6 and Bbeta7: the **pointwise** majorant for one lattice term
of the commutator coefficient `Limit.commCoeffW (symbolB P t) t E w`, in each of the two frequency
regions of `eq:P08-regions` and then in both at once.

## Main definitions

- `commSymbolBConst` — the Region-II (high-low) constant `(9/8) C_(s,sigma)`.
- `commSymbolBLowHighConst` — the Region-I (low-high) constant `9 (2^((sigma+1)/2) + 1)`.
- `commSymbolBRegionConst` — the larger of the two, what a region-free statement pays.

## Main theorems

- `commSymbolBConst_pos`, `commSymbolBConst_nonneg` — positivity of the Region-II constant.
- `commSymbolBLowHighConst_pos`, `commSymbolBLowHighConst_nonneg` — positivity of the Region-I constant.
- `commSymbolBRegionConst_pos`, `commSymbolBRegionConst_nonneg` — positivity of the region-free constant.
- `commB_polyFactor_bound` — the Region-II scalar collapse `X(lam/Y^(1-s) + 1/Y) <= (9/8)(lam Y^s + 1)`
  on abstract reals; the identity behind it is `Y/Y^(1-s) = Y^s`, i.e. the one derivative this
  region loses.
- `abs_symbolB_sub_le_lowHigh` — **the crude symbol bound, valid everywhere**: the difference is at
  most the sum, and the Gevrey triangle inequality absorbs the outer symbol into the shifted one at
  the price of a pure lattice factor.
- `norm_commCoeff_symbolB_lattice_term_le` — **Bbeta6**, the majorant in the high-low region
  `<Z> <= (1/8)<Y>`, where the landed symbol commutator core applies.
- `norm_commCoeff_symbolB_lattice_term_le_lowHigh` — **Bbeta7**, the majorant in the complement
  `<Y> <= 8<Z>`, where it does not.
- `norm_commCoeff_symbolB_lattice_term_le_dichotomy` — the two padded to one region-free majorant.

## Mathematical role

`Limit/Forcing/Commutator.lean` (Bbeta1–Bbeta5) reduced the nonlinear pairing to the commutator
coefficient EXACTLY, with no inequality spent. Everything after that is an estimate of that
commutator, and the estimate splits on the single scalar comparison of `eq:P08-regions`. The two
regions cost different things, and the asymmetry is the content of the split:

- **Region II (high-low, `<Z> <= (1/8)<Y>`)** is where the landed pointwise core
  `LandauDamping.abs_symbolB_sub_commutator_le` (`lem:B-core` = `lem:P08-core`) applies. It gives a
  genuinely small difference, at the price of ONE derivative on the datum side: the surviving
  factor is `lam(t)<Y>^s + 1`, whose first summand becomes the dissipation term `D(t)` of
  `eq:P08-main` (through the symmetric split `lem:P08-split-s`) and whose second becomes the energy
  term. The two are deliberately left unseparated here.
- **Region I (low-high, `<Y> <= 8<Z>`)** has no smallness to exploit and the bound is the crude
  one: `|B(X) - B(Y)| <= B(X) + B(Y)`, with the Gevrey triangle inequality
  `LandauDamping.symbolB_prod_le` absorbing the first summand into the second. NO derivative is
  lost on the datum side — the datum appears as `B(Y) w(Y)` and nothing else — and the entire price
  is the pure lattice factor `<Z>^(sigma+2) e^(lam(t)<Z>^s)`, paid downstream by the field's
  Gevrey-weighted density norm `Limit.traceR` together with the `<l>^(-2)` decay of `W`, which is
  where it belongs: one power of `<Z>` over `B(t;Z)` is refunded exactly by
  `mixedBracket_onLine_mul_norm_fieldCoeff_le`.

Both majorants have the shape the `l^2_k L^2_eta` assembly needs — a pure lattice factor times the
shifted weighted datum — so the `l`-sum that follows is a plain `l^1`-convolution.

## Compatibility notes

- **PROVENANCE CORRECTION: the blueprint's Bbeta7 label is wrong, and the rows here do not repeat
  it.** `_formalization/p21_p08_carrier_bridge.blueprint.md` §7 cites the complement region as
  `lem:P08-V`/`lem:P08-S`. Both labels were resolved against
  `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` rather than read: `lem:P08-V` (line
  1979) is the velocity-moment commutator `V_alpha` and `lem:P08-S` (line 2031) the two
  regularizer-mismatch terms `S^out_alpha`, `S^in_alpha`. Neither is region-split and neither
  concerns `|B(X) - B(Y)|`. The complement region `<Y> <= 8<Z>` is Region I of `eq:P08-regions`,
  whose two estimates are `lem:P08-T2` and `lem:P08-T3`; those are the labels the rows carry. This
  is the second such correction in this packet — the sibling page for `Forcing/Commutator.lean`
  records the same kind of defect on Bbeta5's label — and it is the failure mode `AGENTS.md`
  names: an approved blueprint's own label table is a citation like any other.
- **The Region-I absorption route differs from the source's, deliberately.** See the
  `lem:P08-regionI` alignment row. The short version: the source absorbs `B(X)` onto the field
  symbol `B(Z)` and pays for the resulting `e^(lam<Y>^s)<Y>` out of the Sobolev surplus
  `kappa = sigma - q`; this carrier has no surplus (its outer weight IS `B`), so the absorption
  goes the other way, onto `B(Y)`, which needs no surplus and improves the constant from
  `9^(sigma+1)` to `2^((sigma+1)/2)`.
- **The landed `Gevrey/Nonlinear/Regions.lean` is imported, and that does not put
  `Nonlinear.MainData` on the critical path.** Two facts are reused from it —
  `regionII_mixedBracket_bounds` (`eq:P08-regionII-brackets`) and
  `mixedBracket_le_shifted_add_onLine` — and that module is pure scalar bracket geometry whose own
  imports are Mathlib, three `AnalysisBase` weight modules, `Gevrey/Symbols.lean` and
  `Gevrey/Commutator/FieldBridge.lean`. Nothing from the P08 `MainData` layer is reachable through
  it, so branch (beta)'s scoping decision (`DEC-P21-forcing-carrier`) is unaffected.
- **The absorbed form of the core estimate is not used.**
  `abs_symbolB_sub_commutator_absorbed_le` (`lem:B-comm`) hides its constant behind an existential
  `C_beta` depending on `lam_inf` and buys room below the free `lam`-growth. Bbeta6 does not need
  that room — its `l`-factor is `<Z>^1`, well inside the density norm's own budget
  `<Z>^(sigma+1) e^(lam<Z>^s)` — so the unabsorbed core is used and no `lam_inf`-dependent constant
  enters. That is why every constant on this page is explicit.
- **Both majorants were checked numerically before they were stated.** 300 000 random
  configurations `(s, sigma, lam, t, <X>, <Y>, <Z>)`, with `<X>` ranging over the whole
  geometrically admissible interval `[| <Y> - <Z> |, <Y> + <Z>]`: zero violations in either region,
  and the Region-II constant `9/8` is sharp for this argument (worst-case slack `3e-4` in the log).
  `estimate-lint` was not used, for the reason the blueprint's own §0 gives: neither of these is an
  estimate chain in its vocabulary, and `TOOL-estimate-lint-bracket` records two of its rules as
  false under this project's bracket convention.
- **No landed file was edited.** `Gevrey/Commutator/FieldBridge.lean`,
  `Limit/CauchyRepair/Commutator.lean` and `Limit/Forcing/Commutator.lean` are consumed as they
  stand; the structural template for both theorems is
  `Limit.norm_commCoeff_lattice_term_le`, the same statement at the Sobolev weight.

## Page status

`production`. Nothing on this page is conditional on an undischarged hypothesis: the two region
theorems take only the region indicator `<Z> <= (1/8)<Y>` and its negation — complementary
conditions, both manifestly satisfiable, and the dichotomy theorem takes NEITHER, which is the
strongest available form of the criterion's concrete-instance test. `commB_polyFactor_bound` is
abstract real arithmetic under three sign hypotheses, and every parameter side condition
(`0 <= sigma`, `0 < s <= 1`, `0 <= lam(t)`) is derived from the `LDParameters` hierarchy rather than
assumed. The five `partial` rows are SCOPE divergences (a pointwise step rather than a summed
estimate) and CONSTANT divergences, not conditionality.

## Downstream users

Bbeta8 (`eq:P08-main` on the coefficient carrier), then Bbeta9/Bbeta10
(`GlobalData09.forcingPre`). Nothing consumes this module yet.

## Deferred tasks

- The `l^2_k L^2_eta` assembly of these majorants (Bbeta8) is NOT here. It is the step that turns
  the two lattice factors into `Limit.traceR` by Cauchy-Schwarz against the density norm, splits
  Region II's `lam(t)<Y>^s` between the two arguments of the pairing via `lem:P08-split-s`, and
  produces the `enerSqFun`/`dissD` pair of `eq:P08-main`.
- Whether Bbeta8 case-splits by region (using the two sharp majorants) or uses the dichotomy is
  left open; the dichotomy exists so that the cheaper route is available, and it is lossy in the
  two ways its row records.
