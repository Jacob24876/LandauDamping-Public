---
module_path: LandauDamping/Gevrey/Nonlinear/Interface.lean
import_path: LandauDamping.Gevrey.Nonlinear.Interface
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-mult-diag-note
    declaration: multiplier_tsum_comm
    status: proved
    divergence: stronger than the source, which states the lemma "if the sum is absolutely
      convergent"; the Lean carries no summability hypothesis at all, an unsummable family having
      `tsum` zero on both sides. This is the one P02 Packet C lemma proved here rather than
      interfaced.
  - label: def:P08-field
    declaration: dtSymbol
    status: partial
    divergence: only the *symbol* of the profile derivative is formalized **in this module**, on the
      coefficient side, which is how the source itself describes the operator ("a Fourier multiplier
      with symbol `i(eta - tk)` componentwise"). **Updated 2026-08-07.** This divergence previously
      ended "the differential operator is not connected to the mixed transform ... no declaration
      relates it to the cylinder transform", which is no longer true:
      `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv` (`Gevrey/Nonlinear/DtBridge.lean`) derives
      `IsDtCoeff` from `CoordSobolev.shiftedVelocityDeriv` of a `2pi`-periodic lift, so the carrier
      seam is bridged. **Updated again 2026-08-07.** This divergence then continued "what the bridge
      does not do is exhibit the `L^2` classes ... so no `IsDtCoeff` at nonzero data exists anywhere
      yet"; that is now false. `Gevrey/Nonlinear/DtWitness.lean` proves
      `MemLp (fun p => dtField t G Dz j p.1 p.2) 2 (cylinderMeasure d d)`
      (`Nonlinear.memLp_dtField`) from an `L^1`-and-`L^2` velocity envelope, identifies that field
      with `CoordSobolev.shiftedVelocityDeriv` on the box (`dtField_boxToTorus`), and exhibits an
      `IsDtCoeff` at every `t`, every `d`, an arbitrary lattice mode and an arbitrary Schwartz
      profile (`exists_isDtCoeff_of_mFourier_mul_schwartz`, with `norm_isDtCoeff_witness` giving the
      profile's norm as the velocity profile's `L^2` norm). WHAT REMAINS NARROWER is now this: the
      envelope bundle is not derived for `S_eps f_eps` itself, so a consumer at the packet's own
      profile carries it as a hypothesis (register entry `MATH-P08-Seps-dtbundle`); `IsWeightCoeff`
      is exhibited nowhere; and this row's own statement is still only the *symbol*, on the
      coefficient side, so the row stays `partial`.
  - label: lem:P08-NLfourier
    declaration: dtSymbol_shift
    status: proved
    divergence: the **one step the source's own proof records** -- "the only point to record is the
      cancellation `(eta - t*ell) - t(k - ell) = eta - tk`, i.e. that the symbol of `D_t` evaluated
      at the shifted frequency `Y` equals `i(eta - tk)` and is therefore independent of `ell`" (tex
      326-330). Proved here rather than assumed, over every `t`, `k`, `ell`, `eta`, `j`, with no
      summability and no `ell != 0`; it is what lets `prod_deriv`'s right-hand side carry an
      `ell`-independent scalar outside the sum. **Row added 2026-08-06 at Audit 3 (C1)**, which
      observed that a step the page and the docstring both call load-bearing had no row -- the
      shape of Audit 2's B6, and the same gate blindness: `coverage` matches page bullets to
      declarations, the bullet existed, and rows are optional per declaration.
  - label: ass:P08-S
    declaration: ProfileSliceRegular
    status: partial
    divergence: only the three integrability consequences the coefficient identities actually spend
      are carried - slicewise integrability on the torus, integrability of each slice coefficient in
      the velocity variable, and a mode-uniform `L^1` bound on those coefficients. Smoothness in
      the position variable and the Schwartz property in velocity, which the source assumes and
      from which these follow, are not formalized. **Weakened 2026-08-07 (gate G2-a):** slicewise
      integrability is now asked for **almost every** velocity rather than every velocity, because
      `h` is an `L^2` class and a profile handed over as `MemLp.toLp` of a representative satisfies
      the slice statement only off a null set - the same obstruction that forces `DtBridge.lean` to
      state its regularity on an explicit representative. The two consumers spend it exclusively
      inside an `almost-every v` step, so nothing downstream weakened, and
      `profileSliceRegular_dtField` now exhibits the structure at a constructed profile.
  - label: eq:P08-prodfourier
    declaration: PacketCFourier
    status: partial
    divergence: carried as a hypothesis field **here**, with added `ass:P08-S`-shaped regularity and
      the profile derivative stated through its symbol rather than as a differential operator.
      **This field is discharged** as `prod_deriv_of_shear` in `Interface/Discharge.lean`, so gate
      G2-B is fully discharged and `packetCFourier_of_shear` exhibits a term of this structure; the
      structure retains the field so that branch A of gate G2 stays reachable without touching a
      consumer.
  - label: eq:P08-prodfourier2
    declaration: PacketCFourier
    status: partial
    divergence: carried as a hypothesis field here, with added `ass:P08-S` regularity and an
      `l`-sum over the whole lattice rather than the punctured one. **This field is discharged**
      as `prod_plain_of_shear` in `Interface/Discharge.lean`; the structure retains it so that
      branch A of gate G2 stays reachable without touching a consumer.
  - label: lem:P08-NLfourier
    declaration: NLeps_coeff
    status: partial
    divergence: stated against the `PacketCFourier` interface rather than against the discharged
      theorems, so it inherits the `eq:P08-prodfourier` row's divergences; the interface is now
      inhabited by `packetCFourier_of_shear`, so the statement is no longer conditional on a
      structure with no term. In addition the outer regularizer is carried as a pointwise hypothesis
      on the mixed coefficient rather than through the repository's `srcRealizes`, which is an a.e.
      statement at the `Lp`-based coefficient and does not compose with the pointwise statements this
      slice is built from.
tags:
  - landau-damping
  - gevrey
  - fourier-multiplier
  - shifted-convolution
  - packet-interface
  - transport-symbol
  - asymptotics
---

# P08 slice 7, items 58-60 -- the P02 Packet C coefficient identities

`lem:P08-NLfourier` and `lem:P08-mult-diag-note`. This module is the **statement boundary of gate
G2**: it bundles the three P02 Packet C facts P08 consumes and nothing else from that packet.

## Main definitions

- `dtSymbol` -- the componentwise symbol of the profile derivative, `i(eta - tk)_j`. This is how `def:P08-field` itself describes the operator.
- `IsDtCoeff` -- the coefficient-side characterization of the profile derivative: a family whose mixed coefficients are the profile's multiplied by the symbol.
- `ProfileSliceRegular` -- `ass:P08-S` in the shape the coefficient identities consume, with a **mode-uniform** `L^1` bound on the slice coefficients.
- `PacketCFourier` -- the three identities carried here: the two product displays and their absolute convergence. All three are discharged in `Interface/Discharge.lean`, which also exhibits a term.

## Main theorems

- `dtSymbol_apply` -- the definitional unfolding.
- `dtSymbol_shift` -- **the one point the source's proof records**: the symbol at the shifted frequency equals the symbol at the unshifted one, so the profile derivative contributes a single scalar factor independent of the summation index. Proved, not assumed.
- `multiplier_tsum_comm` -- `lem:P08-mult-diag-note`: a Fourier multiplier distributes over the lattice sum.
- `NLeps_coeff` -- `eq:P08-NLfourier`: the mixed coefficient of the regularized nonlinear term, obtained by applying the interface and then distributing the outer regularizer symbol.

## Mathematical role

Everything P08 estimates is the object `eq:P08-prodfourier` defines. That is why gate G2 was
resolved **B** (discharge) rather than A (interface): an assumed *estimate* that is wrong yields a
theorem weaker than advertised, but an assumed *definition* that is wrong yields a packet that
estimates the wrong object, with every downstream slice building clean and the audit unable to see
it, because the interface would be the audit's own reference for what the object is.

The structure survives the discharge on purpose. It is the statement boundary, so a consumer never
sees whether a given identity is proved or carried, and the fallback to branch A costs no rework.
All three fields are now theorems of `Interface/Discharge.lean` and the structure has a term there,
so nothing stated against it is conditional on an uninhabited hypothesis any more.

The profile derivative is handled through its symbol. That is the source's own description of it,
and it is also the only faithful option available: the repository's shifted derivative acts on the
sup-normed coordinate space while the mixed transform acts on the torus-times-Euclidean cylinder,
and **no declaration in either repository relates the two**. That seam is *not* what blocked the
profile-derivative display: the field takes the coefficient-side characterization as a hypothesis, so
the discharge owed only the symbol algebra, which is `dtSymbol_shift`.

## Downstream users

`Interface/Discharge.lean` (which proves all three of the structure's fields and exhibits a term),
and, when they land, the commutator and decomposition slices of P08.

## Compatibility notes

- Every statement is **pointwise** in the frequency pair, stated against `srcCoeffIntegral` rather
  than the `Lp`-based coefficient, because the shifted arguments are null sets for the latter. Same
  choice, and the same reason, as `AnalysisBase`'s `affineShear`.
- The transported field is spelled through `torusShift`, which is the shear at the **negative**
  time; the convention is pinned in P07's `Gevrey/Background/Identity.lean`.
- All lattice sums run over the whole lattice rather than the punctured one. This agrees with the
  source at the packet's own field, whose zero mode vanishes by definition; same convention as
  `Nonlinear/Trilinear.lean`, tracked by `LBL-P07-F4`.

## Deferred tasks

- **All three fields are now discharged in `Interface/Discharge.lean`**, so `MATH-P08-PCnl-prodderiv`
  is superseded and is the owner's to close. The finite-sum additivity it named was the real work and
  is `srcCoeffIntegral_transported_sum_mul`; the profile derivative it named as logically prior was
  not in fact needed, the field carrying the coefficient-side characterization as a hypothesis.
- **The carrier seam** between the shifted derivative and the mixed transform is **bridged** as of
  2026-08-07, by `Gevrey/Nonlinear/DtBridge.lean` (`MATH-P08-Dt-carrier-seam`). What remains is
  strictly narrower and is the `L^2` obligation: the bridge takes `h` and the derivative image `Dth`
  as `CylinderL2` classes from the caller, and nothing proves
  `MemLp (shiftedVelocityDeriv t g . . j) 2 (cylinderMeasure d d)`, so no `IsDtCoeff` at nonzero data
  is exhibited in the tree yet (register entry `MATH-P08-Dth-memLp`).
  **Updated 2026-08-07:** that `MemLp` is now proved in `Gevrey/Nonlinear/DtWitness.lean`
  (`Nonlinear.memLp_dtField`), and `exists_isDtCoeff_of_mFourier_mul_schwartz` exhibits an
  `IsDtCoeff` at every `t` and every `d`, so the sentence above is superseded. `ProfileSliceRegular`
  is exhibited there too (`profileSliceRegular_dtField`), which also makes this module's
  `ProfileSliceRegular` hypotheses satisfiable rather than merely plausible. Still not derived: the
  envelope bundle for `S_eps f_eps` itself (`MATH-P08-Seps-dtbundle`), `IsWeightCoeff` anywhere, and
  any joint exhibition of `IsDtCoeff` with `IsWeightCoeff` at one datum.
- **No consumer has been re-pointed** from the structure to the discharged theorems. `NLeps_coeff`
  still takes a `PacketCFourier`; that is deliberate (branch A stays reachable) but means the
  interface remains on the public surface.
