---
module_path: LandauDamping/Gevrey/Nonlinear/Algebraic/Steps.lean
import_path: LandauDamping.Gevrey.Nonlinear.Algebraic.Steps
namespace: LandauDamping.Nonlinear
dependency_layer: Kinetic
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-vSeps
    declaration: velocityMul_Seps_expand_elt
    status: proved
    divergence: recorded although the row is `proved`. This is `lem:P08-vSeps` at `gamma = alpha`,
      `h = Lg` -- Step 1 of `prop:P08-decomp` -- lifted from the coefficient identity item 34 proves
      to an equality of `CylinderL2 d d` **elements**. The mathematics is item 34
      (`srcFourierVelocityMul_sepsSymbol_expand`) unchanged; what is new is
      `srcCoeffIntegral_velocityMul`, which says the mixed coefficient of an `L^2` realization of
      `v^gamma F` **is** item 34's `srcFourierVelocityMul gamma (fiberCoeff F k)`, so item 34's
      fibrewise `hSeps` **is** the cylinder-level `IsMultCoeff sigma_eps Lg SepsLg` with no
      transport. The `beta = 0` summand is `S_eps(v^alpha Lg)` by `multiChoose_self_zero` and
      `sepsDerivSymbol_zero`, which is the tex's first term, and the rest is the tex's
      `sum_{0 /= beta <= alpha}`. **Conditional, in the same sense as items 65/66/68**: `hSeps`
      (`def:P08-Seps`) and the multiplier relations for each `T_{d^beta sigma_eps}` are hypotheses,
      no datum exhibits them jointly, and the velocity-moment bundle at every order `p <= |alpha|`
      is items 34/35's own disclosed form of the source's `<v>^{|alpha|}u in L^1`. See
      `MATH-P08-decomp-nonvacuity` and `MATH-P08-Seps-fibre-L1`.
  - label: eq:P08-vSeps-comm
    declaration: Seps_velocityMul_expand_elt
    status: proved
    divergence: recorded although the row is `proved`. Step 3 of `prop:P08-decomp`: item 35
      (`sepsSymbol_mul_srcFourierVelocityMul`) at `gamma = alpha`, `h = f`, lifted to an equality of
      `CylinderL2 d d` elements by the same route as the row above, with item 35's own punctured
      index set `(Finset.Iic alpha).erase 0`. Same conditionality: `hSeps` and `hSepsualpha` are
      **two** separate instances of `def:P08-Seps`, so `prop:P08-decomp` doubles the packet's
      instance count of `MATH-P08-Seps-fibre-L1`.
  - label: def:P08-Seps
    declaration: inner_Seps_symm
    status: proved
    divergence: recorded although the row is `proved`. This is **Step 2** of `prop:P08-decomp` (tex
      1774-1784), the move `<B u_alpha, S_eps B(v^alpha Lg)> = <B S_eps u_alpha, B(v^alpha Lg)>`,
      and it is the provider of `decomposition`'s `hstep2`. It is the self-adjointness clause of
      `def:P08-Seps` specialized to the pairing the proof needs; the general fact --
      *a Fourier multiplier by a real symbol is self-adjoint* -- is
      `CylinderFourier.inner_multiplier_real_symm`, rowed on
      `landaudamping_gevrey_nonlinear_decomposition_extensionality.md` against the same label and
      proved there from `plancherel_inner_sourceNormalized` with no integrability and no
      summability. This row exists because a reader tracing `hstep2`'s provider from
      `decomposition`'s docstring arrives **here**, and the fidelity record must name what they
      find rather than only the general lemma one level down. The tex's second Step-2 claim, that
      `B` commutes with `S_eps`, is not this declaration: it is `isMultCoeff_comm`, applied in
      `decomposition` at `beta = 0`.
  - label: eq:P08-leibniz
    declaration: velocityMul_transport_leibniz_elt
    status: proved
    divergence: recorded although the row is `proved`. This is `eq:P08-leibniz` read on the cylinder
      -- the same identity item 67 proves pointwise on the Euclidean lift `X d x X d`, transported
      to an equality of `CylinderL2 d d` elements through a.e. representatives, so that `B` can be
      applied to it and Step 4 can pair. **Two differences from item 67's own row, both
      generalizations.** (a) The transport factor is `fieldOfCoeff E (x + torusShift (t.v)) j`, the
      shape items 65/66 consume, and it is never differentiated, so no hypothesis on `E` appears --
      no summability, no regularity (`rem:P08-kinematics`). (b) The identity is between `L^2`
      classes rather than pointwise, which is what a caller wanting `B` applied needs. The `C^1`
      hypothesis is the source's own, on the lift `dtLift G` and at order `1`. The `D_t` bundle
      `hDt`/`hDtw` is carried, which is `MATH-P08-Seps-dtbundle` and is faithful because
      `ass:P08-S` literally assumes `D_t S_eps f_eps` is Schwartz in `v`.
  - label: eq:P08-vaLg
    declaration: B_velocityMul_Lg_eq
    status: proved
    divergence: recorded although the row is `proved`. `eq:P08-vaLg` at `gamma = alpha` and at every
      `gamma`, after the weight: `B(v^gamma Lg) = B L w_gamma - sum_j gamma_j B(F_{eps,j}
      w_{gamma-e_j})`. The sum runs over **all** of `Fin d`; the tex writes
      `sum_{j : gamma_j >= 1}`, and `B_velocityMul_Lg_eq_filter` proves the two spellings are the
      same element, so `rem:P08-moment-drop`'s "exactly `d` terms, all at `|gamma| - 1`" is checked
      rather than asserted. `B` is spelled `sobolevGevreyWeight sigma lam s`, not `Gevrey.symbolB`,
      per slice 1's `rem:P08-unused` rule (no `LDParameters`, hence no `m > d/2`). **Conditional**:
      the naming equations for `v^gamma Lg`, `L w_gamma`, `F_{eps,j} w_{gamma-e_j}` and the `D_t`
      families are hypotheses, because naming any of them as a `CylinderL2` element presupposes item
      68's `L^2` conclusion at that datum -- `MATH-P08-decomp-nonvacuity`, H3 and H6.
  - label: eq:P08-topgone
    declaration: inner_Bw_BLw_eq_commutator
    status: partial
    divergence: real-valuedness of `B v^alpha S_eps f_eps(t)` is carried as an explicit hypothesis
      on the lift rather than derived from real-valuedness of `f_eps`, because the equivalence
      between a.e. real-valuedness and conjugate symmetry of the mixed transform is not formalized.
      Two further things this row must not be read as claiming. **(a) The hypothesis is about the
      Euclidean lift, not the cylinder class.** `hureal` is a.e.-realness of
      `u : X d -> X d -> C` w.r.t. `volume`, which is what `lem:P08-drift`(ii) wants; blueprint item
      52, were it proved, would give realness of a `CylinderL2` class w.r.t. `cylinderMeasure`, and
      the descent between the two is formalized nowhere -- so waiting for item 52 would not have
      removed this row (`MATH-P08-conjsym-open`, restated 2026-08-07). **(b) The descent map is a
      free variable.** `hBw`/`hLBw` say that some `descend : (X d -> X d -> C) -> CylinderL2 d d`
      hits `B w_alpha` and `L B w_alpha`, and the map stays a free variable here because
      `decomposition_composed` quantifies over descent maps. Until 2026-08-09 this clause added
      "nothing in either repository constructs such a map and identifies its image, which is the
      new obligation `MATH-P08-decomp-nonvacuity` H10 records"; that is now false.
      `Nonlinear.Witness.descend` (`Gevrey/Nonlinear/Witness/Descent.lean`) constructs it and
      `descend_eq` with `Witness.IsBoxLift.unique` identifies its image, and `witnessMainData`
      discharges both fields at it. H10 is paid and the entry is closed.
      `hdescendI`/`htransportI` are `MATH-P08-drift-imaginary-gate` inherited unchanged, `hdivfree`
      is `lem:P08-annih` with its own `C^1` narrowing (`MATH-P08-fieldC1-open`), and `hdecay` is
      formally unused for the same reason it is unused in `l2_skew_cancellation` (`hIBP` assumes the
      identity `hdecay` would justify). **(c) The period of the `z`-cover is an explicit parameter
      `P`**, shared by `hper`, `hIBP`, `htransport` and `htransportI`, so the caller fixes one
      normalization; `decomposition_composed` instantiates it at `2 * Real.pi`, matching
      `Internal.TorusBox.boxToTorus` and hence `dtLift`. Before 2026-08-08 those gates were fixed
      at the unit cell while the `D_t` gates were on the `2pi` cover, and a continuous lift
      periodic in both `1` and `2pi` is constant in `z`, so the composed bundle was nonvacuous only
      on `z`-trivial data (`MATH-P08-drift-period-cover`). No rescaling enters
      `shiftedVelocityDeriv`; only the periodicity requirement and the integration domain move.
tags:
  - landau-damping
  - gevrey
  - decomposition
  - transport-operator
  - velocity-moment
  - fourier-multiplier
  - self-adjoint
  - skew-cancellation
  - kinetic
---

# P08 slice 10 -- the five steps of `prop:P08-decomp`

`sec:P08-decomp`, tex 1734-1810. The capstone `eq:P08-decomp` is assembled in
`Gevrey/Nonlinear/Algebraic.lean`; what is here are the five things it is assembled from, each its
own theorem so that the capstone's proof is five rewrites.

## Main definitions

- `sepsDerivSymbol` -- `d^beta_eta sigma_eps(k, .)`, the real symbol of `T_{d^beta_eta sigma_eps}`.

## Main theorems

- `sepsDerivSymbol_apply`, `sepsDerivSymbol_zero` -- the unfolding, and that the `beta = 0` member
  **is** `sigma_eps`, so `S_eps` needs no separate convention.
- `velocityMul_Seps_expand_elt` -- **Step 1** (`eq:P08-step1`), `lem:P08-vSeps` at `gamma = alpha`,
  `h = Lg`, as an equality of `CylinderL2 d d` elements.
- `inner_Seps_symm` -- **Step 2** (tex 1774-1784): `S_eps` moves across the pairing. One line, from
  `inner_multiplier_real_symm`.
- `Seps_velocityMul_expand_elt` -- **Step 3** (`eq:P08-step3`), `eq:P08-vSeps-comm` at
  `gamma = alpha`, `h = f`, likewise as an element identity.
- `velocityMul_transport_leibniz_elt` -- `eq:P08-leibniz` on the cylinder, before the weight.
- `B_velocityMul_Lg_eq`, `B_velocityMul_Lg_eq_filter` -- **Step 4** (`eq:P08-vaLg`) and the tex's
  own `sum_{j : gamma_j >= 1}` spelling of it.
- `inner_Bw_BLw_eq_commutator` -- **Step 5** (`eq:P08-topgone`): the top-order transport pairing
  drops out.

## Mathematical role

Steps 1, 3 and 4 are stated as **element** identities in `CylinderL2 d d`, not as coefficient
identities. That is the design, and `Gevrey/Nonlinear/Decomposition/Extensionality.lean` is what
makes it possible; the consequence is that `prop:P08-decomp` carries no Fubini and no summability
side condition anywhere.

**Step 5 lands here, before the capstone, not after it.** `eq:P08-topgone` is stated by the source
as a "moreover" clause of `prop:P08-decomp` but is *proved inside Step 5* and then used; it is an
**input** to `eq:P08-decomp`. The approved blueprint's `deps:[57,69]` for item 70 is backwards, and
following it literally would force Step 5 to be re-derived inside the capstone. Order: 71, then 70,
then 69.

Step 5 is `lem:P08-drift`(ii) (item 57) at `H = CylinderFourier.CylinderL2 d d`, available **by
unification** because `RegularizedVP/SkewCancellation.lean` and `Gevrey/Nonlinear/Cancellation.lean`
are now stated over an abstract complex inner-product space. **No measure seam is crossed** --
nothing here transports `cylinderMeasure` to `volume`, so `MATH-torus-instance` is untouched, and
the `cylinderMeasure = volume` isometry route was measured and rejected.

## Downstream users

`Gevrey/Nonlinear/Algebraic.lean` (`Nonlinear.decomposition`, the capstone), which takes the five
conclusions as `hstep1`-`hstep5`. Item 74 (`thm:P08-main`) will be the first consumer that must
*supply* them at the packet's own datum.

## Compatibility notes

The field is `fieldOfCoeff E (p.1 + torusShift (t . p.2)) j`, the same shape `commutator_coeff` and
`abs_inner_commutator_le` (items 65/66) consume, so `eq:P08-vaLg` composes with `cor:P08-maincomm`
by unification rather than through a translation layer.

`velocityMul_transport_leibniz_elt` reuses `DtBridge.lean`'s lift idiom verbatim -- `dtLift G` and
the `hDt : Dt j (boxToTorus y) v = shiftedVelocityDeriv t (dtLift G) y ((toEuclid d).symm v) j`
shape of `isDtCoeff_of_shiftedVelocityDeriv` -- rather than introducing a second descent.

## Deferred tasks

- No `sorry`/`admit`/`axiom`. Two probes in `Meta/AxiomsAudit.lean`:
  `inner_Bw_BLw_eq_commutator` (the only probe reaching the generalized skew-cancellation layer at
  `H = CylinderL2 d d`) and `B_velocityMul_Lg_eq` (the only one reaching item 67's engine).
- **`MATH-P08-decomp-nonvacuity`.** Every theorem here is conditional on relations that have terms
  *somewhere* and at *no common datum*: `IsMultCoeff sigma_eps` (twice),
  `IsMultCoeff (d^beta sigma_eps)` for each `T_{d^beta sigma_eps}`, the naming equations for
  `v^gamma h` and `F_{eps,j} h`, `ProfileSliceRegular` on about ten elements, the `D_t` bundle
  (`MATH-P08-Seps-dtbundle`), and -- new here -- a descent map from Euclidean lifts to `CylinderL2`
  hitting `B w_alpha` and `L B w_alpha`. The page must not be read as "the five steps hold for
  `f_eps(t)`", only as "the five steps hold for any datum meeting their inputs".
- **`MATH-P08-Seps-fibre-L1`**, cited in the docstrings of Steps 1 and 3: `S_eps` exists only as a
  coefficient symbol, so `hSeps` is assumed and never constructed.
- **`MATH-P08-conjsym-open`** and **`MATH-P08-drift-imaginary-gate`**, both restated 2026-08-07,
  are what Step 5's `alignment:` row discloses. Neither is closed by this module.
