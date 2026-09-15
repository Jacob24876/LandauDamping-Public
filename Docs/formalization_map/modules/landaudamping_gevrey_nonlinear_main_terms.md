---
module_path: LandauDamping/Gevrey/Nonlinear/Main/Terms.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main.Terms
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: prop:P08-decomp
    declaration: decomposition_eq
    status: partial
    divergence: `eq:P08-decomp` at the bundle `Nonlinear.MainData` rather than at `f_eps(t)` --
      `decomposition_composed` instantiated at `sigma := sigma + 1`, `E := fieldSymbol W rho` and
      `F := MainData.Fdrift`, with `hdivfree` discharged. Until 2026-08-09 this row read
      "Nothing in either repository exhibits that bundle at one profile and the all-zero datum
      satisfies it (`MATH-P08-decomp-nonvacuity`)". Both halves are now false:
      `Nonlinear.Witness.witnessMainData` exhibits the bundle and `witness_nondegenerate` rules
      the all-zero datum out, and that entry is closed. The row stays `partial` for the narrowing
      that survives -- the identity holds at a datum meeting the bundle, and the exhibited datum
      is a finite-mode Gaussian packet rather than `f_eps(t)`, so this is not `eq:P08-decomp` for
      the regularized solution. What is new here is that `E` and `F` are identified, so `calC` is
      the paper's commutator and not the more general `<B w_a, B L_E w_a - L_F B w_a>`.
  - label: eq:P08-vaLg
    declaration: vaLg_step
    status: partial
    divergence: `eq:P08-vaLg` (item 71) at every multi-index of degree `<= m` of the bundle, with
      the same conditionality as the row above; `lem:P08-S` consumes it at `gamma = alpha` for
      `S^in` and at `gamma = alpha - beta` for `S^out`.
  - label: cor:P08-maincomm
    declaration: abs_C_le
    status: partial
    divergence: `eq:P08-maincomm` at `w_alpha` of the bundle. Three narrowings travel with it,
      all inherited: the left-hand side carries `(2 * Real.pi) ^ d`, the repository-to-source
      pairing normalization, whose exponent is `n` and equals `d` only because P08 runs at
      `n = d`; the two finiteness clauses of `eq:P08-normnotation` are hypothesized and
      re-exported in conclusion position where the source assumes one; and `streamNormA` is the
      full-lattice density norm (`LBL-P07-F4`).
  - label: lem:P08-V
    declaration: abs_V_le'
    status: partial
    divergence: `eq:P08-V` at the bundle, i.e. item 72 with every hypothesis read off
      `Nonlinear.MainData` instead of assumed at the call site; the estimate itself is unchanged,
      and it carries `abs_V_le`'s own narrowings -- the `(2 * Real.pi) ^ d` normalization and the
      full-lattice `streamNormA`.
  - label: lem:P08-S
    declaration: abs_Sin_le'
    status: partial
    divergence: `eq:P08-Sin` at the bundle -- item 73b with its hypotheses read off
      `Nonlinear.MainData`, and `eq:P08-vaLg` supplied by `vaLg_step` rather than assumed. Same
      inherited narrowings as the `lem:P08-V` row.
  - label: eq:P08-Sout
    declaration: abs_Sout_le'
    status: partial
    divergence: `eq:P08-Sout` at the bundle -- item 73a with its hypotheses read off
      `Nonlinear.MainData` at the shifted indices `alpha - beta`, and `eq:P08-vaLg` supplied by
      `vaLg_step`. Same inherited narrowings as the `lem:P08-V` row.
tags:
  - landau-damping
  - gevrey
  - kinetic
  - multi-index
  - estimates
---

# P08 slice 11e (second half) -- the four terms of `prop:P08-decomp` at one datum

`Main/Data.lean` bundles the hypotheses; this module spends them. For each multi-index `alpha` of
degree `<= m` it produces `prop:P08-decomp`'s identity and the four bounds
`cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S` give for its four terms, **at the same data**.
`Main.lean` is then arithmetic only.

## Main theorems

- `decomposition_eq` -- **item 74.5**, `prop:P08-decomp` (`eq:P08-decomp`) at the bundle.
- `vaLg_step` -- `eq:P08-vaLg` (item 71) at every multi-index of degree `<= m`.
- `memLp_summable_mixedL2_ww_E`, `memLp_summable_mixedL2_ww_D` -- `lem:P08-vSeps-norm` at `w_gamma`, at the two weights, with the finiteness clauses `cor:P08-maincomm` needs.
- `abs_C_le` -- **item 74.6**, `cor:P08-maincomm` (`eq:P08-maincomm`) at the bundle, with H6 discharged.
- `abs_V_le'` -- `lem:P08-V` (`eq:P08-V`) at the bundle.
- `abs_Sin_le'`, `abs_Sout_le'` -- the two halves of `lem:P08-S` at the bundle.

## Mathematical role

**Why `decomposition_eq` fires `decomposition_composed` rather than assuming its conclusion.** The
cheap route (gate G74-B branch B) would take `T_alpha = C_alpha - V_alpha - S^in_alpha +
S^out_alpha` as a hypothesis and let the four quantities be free complex numbers. That saves about
450 lines and makes `thm:P08-main` satisfiable by junk: the composition of `prop:P08-decomp`'s five
steps would stop being compiler-checked, which is precisely what `decomposition_composed` was built
for. Branch A was taken.

**`calC` unfolds into item 66's difference of pairings.** `calC Bwa BLwa LBwa` is
`<B w_a, B L w_a - L B w_a>`, and `inner_sub_right` turns it into
`<B w_a, B L w_a> - <B w_a, L B w_a>`, which is `abs_inner_commutator_le`'s left-hand side on the
nose. That is what `eq:P08-Cdef`'s deliberate spelling was for.

## Two instantiations that are easy to get wrong

**`sigma := sigma + 1`.** `abs_inner_commutator_le` weights at `sigma + 1` while
`decomposition_composed` takes a free `sigma`. `MainData`'s `IsWeightCoeff` fields are all at
`sigma + 1`, so item 69 is instantiated one step up. At `sigma` the two `B w_alpha` would be
different objects and the mismatch would surface only at the last step.

**`E := fieldSymbol W rho`.** Item 69's coefficient field and item 66's are then literally the same
term, so `MainData.hLw` and `MainData.hLBWfield` serve both. `LBW alpha` carries **both**
characterizations -- item 69's descent identification `descend (skewIntegrand t F (ulift a)) = LBW a`
and item 66's a.e. field product -- about one element; that is what "`E = F`" means operationally,
and no second element is introduced.

## Downstream users

`Gevrey/Nonlinear/Main.lean`.

## Compatibility notes

`decomposition_eq` carries `set_option maxHeartbeats 1000000` with its reason in a comment:
`decomposition_composed` has sixty-six explicit hypotheses, all supplied by named argument, and the
single application exceeds the default budget on this machine. The cost is one unification problem,
so splitting the call would not help.

## Deferred tasks

None of its own. Every row above is `partial` for the conditionality recorded on
`landaudamping_gevrey_nonlinear_main_data.md` and on `..._main.md`; nothing new is deferred here.
