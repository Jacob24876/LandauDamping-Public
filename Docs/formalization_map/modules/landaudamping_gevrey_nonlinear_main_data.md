---
module_path: LandauDamping/Gevrey/Nonlinear/Main/Data.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main.Data
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: def:P08-field
    declaration: divfree
    status: partial
    divergence: `eq:P08-divfree` at the packet's own drift field -- `lem:P08-annih` (item 50)
      applied through `MainData.hFpull`, which is `def:P08-field`'s "the field is evaluated at
      `z + t v`" clause reified as a hypothesis rather than derived. The Lean statement is
      therefore about any `MainData`, not about `F_eps(t)` itself, and it spends exactly two
      things -- the pullback identity and componentwise differentiability of the field, which is
      `lem:P08-annih`'s own hypothesis (`MATH-P08-fieldC1-open`).
  - label: ass:P08-S
    declaration: isDtCoeff_ww
    status: partial
    divergence: The `D_t` half of `ass:P08-S` at `w_gamma = v^gamma g`, in the coefficient form
      `cor:P08-maincomm` consumes, derived from `prop:P08-decomp`'s pointwise characterization by
      `isDtCoeff_of_shiftedVelocityDeriv`. The derivation is exact; what is narrower than
      `ass:P08-S` is that the regularity is reified as a carried `DtBridgeRegular` bundle per
      multi-index rather than deduced from smoothness of the profile, and that nothing exhibits
      that bundle at `f_eps(t)` (`MATH-P08-decomp-nonvacuity`).
tags:
  - landau-damping
  - gevrey
  - kinetic
  - multi-index
  - transport
---

# P08 slice 11e -- the datum bundle `thm:P08-main` is conditional on

`Nonlinear.MainData` is the hypothesis list that `thm:P08-main` carries: `prop:P08-decomp`'s
bundle at `sigma + 1` and `E = fieldSymbol W rho`, plus what `cor:P08-maincomm`, `lem:P08-V` and
`lem:P08-S` add at the same data, **less** two hypothesis classes discharged in this module.

## Main definitions

- `MainData` -- the bundle: profiles, their names, the coefficient relations, `ass:P08-S`, the `D_t` data, the transport field, and `lem:P08-drift`'s gates.

## Main theorems

- `mem_multiIndexLeDeg_of_mem_Iic` -- `Finset.Iic alpha` sits inside `multiIndexLeDeg d m` when `alpha` does; how the bundle's `multiIndexLeDeg`-indexed hypotheses reach item 69's `Iic`-indexed ones.
- `mem_multiIndexLeDeg_sub` -- truncated multi-index subtraction does not raise the total degree.
- `dtLift_velocityMonomial_mul` -- `dtLift (v^gamma . G) = v^gamma . dtLift G`, the `rfl` that makes item 69's `D_t w_gamma` hypothesis feed `isDtCoeff_of_shiftedVelocityDeriv`.
- `seps_fibre` -- `def:P08-Seps` read on `Background.srcFourier` of the fibres, item 37's spelling.
- `rep_ww` -- the velocity-weighted lift represents `w_gamma`.
- `isDtCoeff_ww`, `isDtCoeff_BW` -- **H6 discharged**, at `w_gamma` and at `B w_gamma`.
- `divfree` -- **H9 discharged**: `lem:P08-annih` at the packet's field.

## Mathematical role

Ten hypothesis classes (H1-H10 of `_formalization/p08_item69_decomposition.blueprint.md`) come due
at once here. Two are genuinely paid:

**H6, the `D_t` bundle.** `cor:P08-maincomm` wants `IsDtCoeff t w Dtw`, a statement about
`srcCoeffIntegral`; `prop:P08-decomp` characterizes `D_t` *pointwise through the lift*. Those are
different objects, and `isDtCoeff_of_shiftedVelocityDeriv` (which closed
`MATH-P08-Dt-carrier-seam` on 2026-08-07, and whose first consumer this is) bridges them. The cost
is one `DtBridgeRegular` per multi-index on each of `w_gamma` and `B w_gamma` -- which is
`ass:P08-S` again, so this removes two `IsDtCoeff` hypotheses and adds a bundle the source already
assumes.

**H9, `hdivfree`.** `shiftedDivergence_realTransport_eq_zero` gives it from componentwise
differentiability alone, once `F` is known to be the free-transport pullback of a real field --
which is `def:P08-field`, carried here as `hFpull`.

The other eight are carried, each for a measured reason: `MATH-P08-Seps-fibre-L1` (H1), Audit 8's
naming circularity (H3), the fact that `exists_unique_realizes_of_bound` applies to `sigma_eps` but
not to `d^beta sigma_eps` (H4), `MATH-P08-conjsym-open` (H7), `lem:P08-drift`'s
integration-by-parts gates (H8), and the absence of any construction of `descend` (H10). H2 and H5
are `ass:P08-R`(Rb) and `ass:P08-S`, which the source assumes too.

## The `E = F` identification

`decomposition_composed` binds the coefficient field `E` (which defines `L` in Step 4) and the
drift field `F` of Step 5 **independently** (finding F-A), so its `calC Bwa BLwa LBwa` is a genuine
commutator only when the two agree. `MainData` ties them by three fields: `Efield` (the real field
on the box), `hEfield` (its complexification is `fieldOfCoeff (fieldSymbol W rho)` read through
`boxToTorus`), and `hFpull` (`Fdrift` is its free-transport pullback). `E` is then instantiated at
`fieldSymbol W rho`. This is the promise commit `4c576d0` recorded against
`eq:P08-Cdef`'s alignment row.

`hEfield` is unsatisfiable unless `E_eps(t, .)` is **real**, which by `lem:P08-real`(ii) needs
`W-hat` real and even -- so `thm:P08-main` threads `hWre`/`hWev`. Register: `MATH-P08-Wreal`,
whose trigger names exactly this second consumer. Defining `Efield` by taking real parts of
`fieldOfCoeff` instead would need the conjugate-symmetry-to-realness step of
`MATH-P08-conjsym-open`; gate G74-F declined it.

## Compatibility notes

**One flat structure, not the approved blueprint's two.** `_formalization/p08_slice11_main.blueprint.md`
plans a per-`alpha` `DecompWitness` inside an outer `MainData`. A single bundle whose fields are
**families over multi-indices** is used instead, because every object `lem:P08-S` needs at `beta`
is the same object item 69 needs at `alpha - beta`: `w_beta`, `L w_beta`, `B L w_beta`,
`D_t w_beta`, `F_j w_{beta-e_j}` and `v^beta L g` are one family each, read at a shifted index. The
two-layer shape would duplicate all of them. It also makes the sharing *stronger*: one `f`, one
`g = S_eps f`, one `L g`, one lift `G`, one descent map, for every `alpha` at once, which is what
the source has. Both shapes are `faithfulness: helper` -- no source statement changes.

Only the symbol images `T_{d^beta sigma_eps}(.)` are genuinely two-index and are carried as
two-index families.

## Downstream users

`Gevrey/Nonlinear/Main/Terms.lean` (the four terms of `prop:P08-decomp` at one datum) and
`Gevrey/Nonlinear/Main.lean` (`thm:P08-main`, `cor:P08-verbatim`).

## Deferred tasks

**`MainData` is inhabited, nondegenerately, and `MATH-P08-decomp-nonvacuity` is closed** (2026-08-09).
`Nonlinear.Witness.witnessMainData` (`Gevrey/Nonlinear/Witness.lean`) is a term of this structure on
`0 < d`, `0 <= s < 2`, `0 < tau`, with `lam`, `sigma`, `eps`, `m`, `t` and the field mode `l0` all
free, and `Witness.witness_nondegenerate` proves eleven nondegeneracy conjuncts about its named
objects at every multi-index -- including `BLw alpha /= LBW alpha`, which rules out the all-zero
datum. What remains open about that datum is `MATH-P08-witness-calC-nonzero` (the *pairing* `calC`,
as against the commutator inside it) and `MATH-P08-witness-dim-positive` (the datum needs `0 < d`,
because `RegularizedVP.fundamentalDomain` is empty at `d = 0`).

*Correction, 2026-08-09, kept rather than deleted.* This section read "**Nothing in the tree
satisfies `MainData`, and the all-zero datum does** -- `MATH-P08-decomp-nonvacuity`, restated in
the commit that landed this module with the class-by-class disposition above. A witness that closes
it must carry an explicit nondegeneracy conclusion about named objects, at `lam /= 0`; the sole
identified obstruction is `MATH-P08-gevrey-schwartz-multiplier`." Every clause of that has been
overtaken. The first two are falsified by the witness. The demand for an explicit nondegeneracy
conclusion was met and was the right demand. The last clause was true for exactly one commit: this
page landed with `d1ad95e`, and `f7d1dad` -- its immediate successor, and still before the Stage C
build began -- closed `MATH-P08-gevrey-schwartz-multiplier` on `AnalysisBase`'s Gevrey-Gaussian
Schwartz map. The witness is not at `lam /= 0` in any case; it is at **arbitrary** `lam`, which is
strictly stronger than what this section asked for.

Inherited unchanged: `MATH-P08-Seps-fibre-L1`,
`MATH-P08-Seps-witness`, `MATH-P08-Seps-dtbundle`, `MATH-P08-conjsym-open`,
`MATH-P08-drift-imaginary-gate`. `MATH-P08-fieldC1-open` narrows here: this module spends only
componentwise differentiability of the field, which is `lem:P08-annih`'s own hypothesis.
