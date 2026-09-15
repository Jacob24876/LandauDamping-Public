---
module_path: LandauDamping/Gevrey/Nonlinear/Interface/Discharge.lean
import_path: LandauDamping.Gevrey.Nonlinear.Interface.Discharge
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-prodfourier2
    declaration: prod_plain_of_shear
    status: partial
    divergence: **proved, not carried** - this is gate G2-B for the plain product display, in
      `PacketCFourier.prod_plain`'s shape verbatim. Two disclosed narrowings against the source.
      First, the standing regularity enters as the explicit `ProfileSliceRegular` bundle rather than
      as smoothness plus the Schwartz property. Second, the lattice sum runs over the whole lattice
      rather than the punctured one, which agrees with the source at the packet's own field because
      its zero mode vanishes by definition.
  - label: eq:P08-prodfourier
    declaration: prod_deriv_of_shear
    status: partial
    divergence: **proved, not carried** - this is gate G2-B for the profile-derivative display, in
      `PacketCFourier.prod_deriv`'s shape verbatim, so the structure's last open field is now
      derived. Three disclosed narrowings against the source. First, the profile derivative enters
      as a *given* family pinned by `IsDtCoeff`, the coefficient-side symbol characterization, rather
      than as the differential operator applied to the profile, the source's own description of the
      operator being the symbol. **Updated 2026-08-07:** the reason recorded here used to be that the
      two carriers are unrelated; they are now related, by
      `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv` (`Gevrey/Nonlinear/DtBridge.lean`), so what is
      left is that this declaration has not been re-pointed at that bridge and that the bridge takes
      the `L^2` classes from its caller. Second, the standing regularity enters as the explicit
      `ProfileSliceRegular` bundle on each component of the derivative image rather than as
      smoothness plus the Schwartz property. Third, the lattice sum runs over the whole lattice
      rather than the punctured one, which agrees with the source at the packet's own field because
      its zero mode vanishes by definition. The scalar factor is collapsed to an index-independent
      one by `dtSymbol_shift`, which is the single step the source's proof records.
  - label: lem:P08-NLfourier
    declaration: summable_of_shear
    status: partial
    divergence: only the lemma's **absolute-convergence clause** is this declaration's content - the
      statement that the lattice sum of both product displays converges absolutely - not the Fourier
      action of the regularized nonlinear term, which is `NLeps_coeff`. The standing regularity
      enters as the explicit `ProfileSliceRegular` bundle, and the mode-uniform bound it supplies is
      what dominates the sum uniformly in the shifted frequency.
tags:
  - landau-damping
  - gevrey
  - shifted-convolution
  - shear-sign
  - gate-g2b
  - asymptotics
---

# P08 slice 7, gate G2-B -- the discharge of the two product displays

`prod_plain_of_shear`, `prod_deriv_of_shear` and `summable_of_shear` prove the three P02 Packet C
coefficient facts P08 consumes from `Interface/Convolution.lean`'s analytic core, rather than
assuming them, and `packetCFourier_of_shear` assembles them into a **term** of `PacketCFourier d`.

## Main theorems

- `prod_plain_of_shear` -- the plain product display, discharged: the mixed coefficient of a profile multiplied by the transported field component is the shifted convolution of the field coefficients with the profile's. Stated in `PacketCFourier.prod_plain`'s shape.
- `summable_of_shear` -- the absolute convergence of both lattice sums, discharged. Stated in `PacketCFourier.summable`'s shape.
- `prod_deriv_of_shear` -- the profile-derivative display, discharged: the finite-sum analytic core, then `IsDtCoeff` and `dtSymbol_shift` to produce the index-independent scalar factor, then `Summable.tsum_finsetSum` and `Finset.sum_mul` to reach the field's shape. Stated in `PacketCFourier.prod_deriv`'s shape.
- `packetCFourier_of_shear` -- **the witness**: `PacketCFourier d` is inhabited, at every dimension.

## Mathematical role

Gate G2 was resolved **B**, discharge, against the planner's recommendation, on the ground that the
profile-derivative display *defines* the object the packet estimates: an assumed definition that is
wrong yields a packet that estimates the wrong object, with every downstream slice building clean.

This module pays that bill in full. All three fields are proved, and the witness removes a risk no
gate in this repository can see -- a theorem conditional on a structure with no term is true for
uninteresting reasons, and `check_axioms`, `lake build` and `check_no_sorry` are all blind to it.
The witness is at **every** dimension, not at a degenerate one: two of the three fields bind a
component index, so a term at dimension zero would prove nothing about either.

The structure survives the discharge on purpose. It stays the statement boundary, so a consumer
never sees whether a given identity is proved or carried; what changed is that it is now provably
satisfiable.

## The seam that is *not* needed here

The profile-derivative display does not require a bridge between the repository's shifted derivative
and the mixed transform. `PacketCFourier.prod_deriv` takes the coefficient-side symbol
characterization as a *hypothesis*, so the caller supplies the derivative image and this module owes
only the algebra of the symbol. That algebra is `dtSymbol_shift`, proved in `Interface.lean`. The
carrier seam is therefore untouched by this discharge and stays open.

## The shear sign, checked, and the composition check

The hypotheses spell the transported field with `torusShift` added to the position argument -- the
shear at the **negative** time, by `shearMap_neg_apply` -- and the conclusions produce the velocity
frequency as a **difference**. That the first forces the second is `Convolution.lean`'s
`torusSynthesis_shift` followed by `srcKernel_mul_phase`.

The composition check the blueprint asks for was performed and is recorded in the module docstring:
the shift the profile-derivative display produces is literally the same term the plain display
produces, both being placed by the same analytic core, and the source writes the same shift in both
neighbouring displays. The scalar factor introduces no second sign, being index-independent by
`dtSymbol_shift`. This is the first of the blueprint's two required sign checks; the second is owed
at item 65 and must be performed independently there, since a single check at one end is what lets a
sign error through.

## Downstream users

None yet. When the commutator and decomposition slices are re-pointed they should consume these
theorems, or `packetCFourier_of_shear`, in place of the carried fields.

## Compatibility notes

- Pointwise in the frequency pair, like everything else in the slice.
- The whole-lattice sum convention is `LBL-P07-F4`'s.
- The mode-uniform bound stays bound outside the mode index in every statement.

## Deferred tasks

- **Gate G2-B is now fully discharged**, so the register entry `MATH-P08-PCnl-prodderiv` -- filed
  when only the plain display was proved -- is superseded by `prod_deriv_of_shear` and
  `packetCFourier_of_shear` and is the owner's to close.
- **No consumer has been re-pointed.** `NLeps_coeff` and item 65's `commutator_coeff` still take a
  `PacketCFourier` argument rather than using the witness, so their statements are unchanged; only
  their vacuity exposure is gone.
