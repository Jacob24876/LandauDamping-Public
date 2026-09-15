---
module_path: LandauDamping/Gevrey/Density/BootstrapImprovement/Split.lean
import_path: LandauDamping.Gevrey.Density.BootstrapImprovement.Split
namespace: LandauDamping.Density
dependency_layer: Kinetic
status: partial
source: p13-density-bootstrap-improvement
alignment:
  - label: lem:P13-split
    declaration: Hnl_eq_THL_add_TLH_add_THH
    status: partial
    divergence: The xi- and tau-integrability of each region's integrand is carried as named
      hypotheses -- six of them, one pair per region -- rather than derived from absolute
      convergence of the ell-sum, as the source's proof derives them by domination against
      `S(tau,xi)`. Nothing in the landed density tree currently produces that dominating
      function, and both `Density.assembly_flat` and `Density.Nb_easy_flat_le` take their
      integrability the same way.
tags:
  - landau-damping
  - p13
  - gevrey
  - density
  - assembly
---

# The `T_HL` identification (`lem:P13-split`)

## Main theorems
- `Hnl_eq_THL_add_Tnl` -- the two-region form `H_nl = T_HL + T_nl`, the one the landed density tree is stated in.
- `Tnl_eq_TLH_add_THH` -- the complementary term's own split, `T_nl = T_LH + T_HH`, driven by P11's landed partition lemma.
- `Hnl_eq_THL_add_TLH_add_THH` -- **`lem:P13-split` (`eq:P13-split-identity`)**, the source's own three-region identity `H_nl = T_HL + T_LH + T_HH`.
- `hHsplit_of_Hnl` -- the consumer-facing packaging: `Density.assembly_flat_of_P12`'s `hHsplit` and its `hsplitHL`, produced simultaneously at the instantiation where the abstract `THL` is `Density.THL` and the abstract `Tnl` is `Density.Tnl`.

## Mathematical role
The `ell`-sum is split by `tsum_split_HL` / `tsum_split_notHL` under the source's standing
absolute convergence, the resulting integrands are integrated separately in `xi` and then in
`tau`, and the outer minus sign is distributed. No estimate is used and no constant appears.

The `HL^c` integrability data that the two-region route needs is *derived* inside
`Hnl_eq_THL_add_TLH_add_THH` from the `LH` and `HH` data, so the headline identity's hypothesis
list is exactly the source's three regions.

## Compatibility notes
**What "P13 discharges `hsplitHL`" does and does not mean (source flag F2).**
`assembly_flat_of_P12`'s `hsplitHL` is a hypothesis identifying an *abstractly quantified* `THL`
with `Density.THL`. It cannot be proved as a free-standing theorem -- it is a constraint on a
universally quantified function -- and it is not proved here. What it can be is `rfl` at the
instantiation `THL := Density.THL`, which is the second conjunct of `hHsplit_of_Hnl`. What P13
genuinely adds is the *first* conjunct, the identity that makes that instantiation compatible
with `hHsplit`. The docstrings here say exactly that and never say "hsplitHL is now proved".

**Neither `assembly_flat` nor `assembly_flat_of_P12` changes signature.** Dropping `hsplitHL` at
the source is a separate edit with its own gate and is deliberately not folded in here, which is
why `MATH-P11-THL` narrows rather than closes on this module. `hfin` and `hres`/`hid` are
untouched.

**The third hypothesis a caller still owes** -- `hsplit`, the explicit formula for `Tnl` --
is `Density.Tnl_eq_hsplit_rhs` in the `Regions` module, not part of `hHsplit_of_Hnl`'s output.

The declaration is named for `hHsplit` and not for `hsplitHL` because, at this instantiation, the
`hsplitHL` conjunct is literally `X = X`. All of the theorem's content is the other conjunct, so
naming it for `hsplitHL` would advertise the empty half. The blueprint's item 7 called it
`hsplitHL_of_Hnl`; the rename is the P13 audit's non-blocking finding N3 and changes no
statement.

## Downstream users
Any caller of `Density.assembly_flat_of_P12`, including
`LandauDamping.Gevrey.Density.BootstrapImprovement`'s `density_improvement`, which takes
`hHsplit` and `hsplitHL` as hypotheses inherited verbatim from that theorem.

## Deferred tasks
Decision gate G2 branch (a) is what makes the `alignment:` row above `partial`. Deriving the six
integrability side conditions by domination -- branch (b) -- needs a landed dominating function
`S(tau,xi)` for the `ell`-sum, which no packet has produced; it is the same gap `ass:P12-standing`
papers over at the source.
