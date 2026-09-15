---
module_path: LandauDamping/Gevrey/Density/BootstrapImprovement/Regions.lean
import_path: LandauDamping.Gevrey.Density.BootstrapImprovement.Regions
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: production
source: p13-density-bootstrap-improvement
alignment:
  - label: eq:P13-regions
    declaration: indHL_add_indNotHL
    status: proved
  - label: eq:P13-regions
    declaration: indLH_add_indHH
    status: proved
  - label: eq:P13-Hnl
    declaration: Hnl
    status: proved
  - label: eq:P13-THL
    declaration: Tnl
    status: proved
  - label: eq:P13-termwise
    declaration: tsum_split_HL
    status: proved
tags:
  - landau-damping
  - p13
  - gevrey
  - density
  - indicator
---

# The region indicators, the `ell`-summand and the four region terms

## Main definitions
- `indHL`, `indNotHL`, `indLH`, `indHH` -- the four region indicators of `eq:P13-regions` as the ℂ-valued factors the integrands carry. `indHL` is definitionally the spelling inside `Density.THL`'s body, and `indNotHL` the spelling inside `Density.assembly_flat`'s `hsplit`.
- `nlSummand` -- the `ell`-summand of `eq:P13-Hnl` with the region indicator factored out, written character-for-character against those two landed bodies.
- `Hnl` -- **`eq:P13-Hnl`**, the full nonlinear source term at the generic outer regularizer `r` of correction C2.
- `Tnl` -- **`eq:P13-THL` on the complementary region**, i.e. P11's `T_nl`, the term `assembly_flat`'s `hsplit` constrains.
- `TLH`, `THH` -- the `LH` and `HH` terms of the source's own three-way split.

## Main theorems
- `indHL_def`, `indNotHL_def` -- the two indicators are the landed spellings on the nose (`rfl`).
- `indHL_add_indNotHL` -- **`eq:P13-regions`, the two-region half**: `1_HL + 1_{HL^c} = 1` at the ℂ-valued indicator.
- `indLH_add_indHH` -- `1_LH + 1_HH = 1_{HL^c}`, P11's landed `Density.indicator_LH_add_indicator_HH` transported from `ℝ` and from the lattice index to the ℂ-valued, `xi`-indexed spelling. The partition fact itself is not re-proved.
- `norm_indicator_one_le_one`, `norm_indHL_le_one`, `norm_indNotHL_le_one`, `norm_indLH_le_one`, `norm_indHH_le_one` -- every region indicator is a contraction.
- `THL_eq_indHL` -- the transcription check for `Density.THL`, i.e. that the landed reaction term is the `indHL`-weighted `nlSummand` sum modulo `mul_assoc`.
- `Tnl_eq_hsplit_rhs` -- the transcription check for `assembly_flat`'s `hsplit`, i.e. that `Tnl` at the flat regularizer is syntactically that hypothesis's right-hand side.
- `summable_mul_nlSummand` -- absolute convergence of the `ell`-sum survives multiplication by any contraction.
- `tsum_split_HL` -- **`eq:P13-termwise`**, the two-region form: an absolutely convergent `ell`-sum splits along `1 = 1_HL + 1_{HL^c}`.
- `tsum_split_notHL` -- the complementary region's own split, `1_{HL^c} = 1_LH + 1_HH`.

## Mathematical role
The bookkeeping half of `lem:P13-split`. Nothing here is an estimate and no constant is
introduced -- every statement is an identity between already-defined objects, or the summability
that licenses one (`rem:P13-split-is-bookkeeping`).

The source states the partition three ways, but every landed estimate in the density tree is
stated at `HL` versus `not HL` (correction C2 of `Gevrey/Density/Splitting.lean`). Both are
carried here, which is what lets `lem:P13-split` land in the source's own three-region form
without any landed statement being restated.

## Compatibility notes
**Three spellings of the indicator-times-one pattern coexist in this repo.** `Density.THL` and
`assembly_flat`'s `hsplit` use `Set.indicator S (1 : EuclideanSpace R (Fin d) -> C) xi`; the
natural `fun _ => (1 : C)` is defeq but not syntactically equal; and P11's landed partition lemma
`Density.indicator_LH_add_indicator_HH` uses a third, `fun _ => (1 : R)`, over the *lattice*
variable. `indHL`/`indNotHL` fix the first of these as the module's convention, and
`indLH_add_indHH` is the transport from the third.

**The transcription checks are load-bearing.** `THL_eq_indHL` and `Tnl_eq_hsplit_rhs` both close
by `simp only [..., mul_assoc]` alone. If either ever fails, `nlSummand` has drifted from
`Reaction/Transfer.lean:535-538` and every split identity downstream becomes unwinnable; the fix
is the definition, not the proof.

**The `ell`-sum's absolute convergence is quoted, not proved.** It is the source's own standing
hypothesis (`ass:P12-standing`, `eq:P10-field-summable`, itself P08 `lem:P08-NLfourier`), carried
as a named hypothesis on exactly the two statements that need it and never as a module
assumption.

**Two labelled tex environments have no row of their own, deliberately.**
`def:P13-regions` is a quotation of P11 `def:P11-frequencies` / `def:P11-split`; its whole
content is the display `eq:P13-regions`, which has the two rows above (one per half of the
partition), so a third row would double-count. `def:P13-H` is a quotation of P11
`prop:P11-volterra-flat`; of its three displays only `eq:P13-Hnl` is P13's, and it has a row --
`eq:P13-Hin` and the clause that `H_eps` solves P10's regularized density equation are P11's and
are recorded there, not here. Neither omission is a gap.

## Downstream users
`LandauDamping.Gevrey.Density.BootstrapImprovement.Split` (`lem:P13-split`), and through it any
caller of `Density.assembly_flat_of_P12` that needs to discharge `hHsplit` and `hsplitHL`
simultaneously.

## Deferred tasks
None.
