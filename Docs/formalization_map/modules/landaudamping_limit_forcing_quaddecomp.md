---
module_path: LandauDamping/Limit/Forcing/QuadDecomp.lean
import_path: LandauDamping.Limit.Forcing.QuadDecomp
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-vSeps-comm
    declaration: Seps_eq_sepsMoment_sub
    status: partial
    divergence: "The label's identity at this project's velocity-moment normalization, which is
      the OPPOSITE Fourier convention: `Limit.sepsMomentTerm` (`Limit/Smoothing/Term.lean`) carries
      `(-i)^|gamma|` where `eq:P08-vSeps` carries `i^|beta|`, because the repo's coefficient family
      is `c_alpha = (-1)^|alpha| (v^alpha h)^`. Every constant downstream inherits the flip
      consistently, so the landed terms are correct; it is recorded because it is a real difference
      from the display and was previously unrecorded. The `Finset.Iic` index and the `gamma = 0`
      split are the label's own."
  - label: eq:P08-vSeps
    declaration: sepsMoment_eq_Seps_add
    status: partial
    divergence: "As the `eq:P08-vSeps-comm` row: the label's identity rearranged, at this
      project's `(-i)^|gamma|` moment normalization rather than the display's `i^|beta|`."
  - label: prop:P08-decomp
    declaration: regQuadMoment_eq_Seps_add
    status: partial
    divergence: "Step 1 of the label's proof only -- pulling the outer `S_eps` off the velocity
      weight -- read at `Limit.regQuadMoment`, which is definitionally `sepsMoment eps` of the
      transported family. The label itself is `re_coeffPairing_regQuadMoment_decomp`."
  - label: eq:P08-Vdef
    declaration: momentDropTerm
    status: partial
    divergence: "The label's `V_alpha` summand `alpha_j F_(eps,j) w_(alpha-e_j)` as a coefficient
      field, with the sign of `Limit.dtMoment` rather than of `eq:P08-leibniz`: the repo's
      `dtMoment` is the transport of the moment, `L(v^alpha .)`, whose remainder is
      `+ alpha_j c_(alpha-e_j)`, while the source's display is written for `v^alpha (Lg)`, whose
      remainder is `- gamma_j`. Same statement read in opposite directions; the sign here was
      RECOMPUTED from `Limit.dtMoment_apply`, not transcribed."
  - label: eq:P08-leibniz
    declaration: shearDot_dtMoment_eq
    status: partial
    divergence: "The label's Leibniz rule pushed through `Limit.shearDot`'s lattice sum, at the
      repo's `+` convention (see the `eq:P08-Vdef` row), and under two summability licences the
      source does not state -- they are the price of splitting one `tsum` into `1 + d`, exactly as
      P21's Bbeta3 pays its `h1`, `h2`."
  - label: lem:P08-drift
    declaration: re_coeffPairing_shearMulCoeff_eq_comm
    status: partial
    divergence: "The REAL-PART form, i.e. the content of the label's clause (i) (`the pairing is
      purely imaginary`), NOT clause (ii) (`= 0` for real-valued `u`): the Lean carries no realness
      hypothesis on the paired function, so the source's `it:Ra` / `lem:P08-real`(iii) and the
      `Nonlinear.MainData` field `hureal` (`MATH-P08-conjsym-open`) are removed by construction
      rather than discharged. `rem:P08-why-real` records that the source needs (ii) only because it
      bounds the MODULUS of the pairing, where the energy identity this feeds sees the real part
      alone. Not proved here: this is P21's landed
      `Limit.re_inner_symbolB_shear_eq_re_inner_comm` re-read at a `Limit.shearMulCoeff` through
      `shearMulCoeff_dtSymbol_eq_shearDot_dtMul`, so it inherits that declaration's nine
      hypotheses, here bundled as `ShearCancelLicence`."
  - label: eq:P08-decomp
    declaration: re_coeffPairing_regQuadMoment_decomp
    status: partial
    divergence: "The label's four families, in its order, at this project's conventions rather than
      its display's. Four differences, none of them a weakening of the content: (i) the `V` family
      enters with `+` because `Limit.dtMoment` is `L(v^alpha .)` while `eq:P08-decomp` is written
      for `v^alpha (Lg)`; (ii) the transport slot of both mismatch families is written at
      `Limit.regQuadMoment`'s own spelling `shearDot t F (dtMoment t (sepsMoment eps a) .)` rather
      than the display's `B(v^alpha Lg)`; (iii) `Limit.sepsMomentTerm`'s constant `(-i)^|gamma|` is
      left INSIDE the first slot rather than pulled out as `conj(i^|beta|)` --
      `Limit.coeffPairing_gevreyMul_const_mul_left` is the move that does that and it is deferred
      to the consumer; and (iv) the identity is stated under the licence bundle
      `Limit.RegQuadLicence`, five analytic clauses the source's standing `L^2`/Schwartz
      hypotheses supply without stating. AND ONE THAT IS: (v) the label is an identity of the
      PAIRINGS, `T_alpha = C_alpha - V_alpha - S^in_alpha + S^out_alpha`; the Lean proves `Re` of
      it. That is forced rather than chosen -- the cancellation step quotes P21's
      `Limit.re_inner_symbolB_shear_eq_re_inner_comm`, itself an identity of real parts, so no
      complex-valued form of the `C` term exists anywhere in the tree
      (`landaudamping_limit_forcing_commutator.md` records the same narrowing on that input). It
      costs nothing downstream, because the energy identity this feeds sees the real part alone,
      and it is what buys the removal of the source's realness hypothesis."
tags:
  - landau-damping
  - p22
  - p08
  - decomposition
  - cancellation
  - moment
  - coefficient-carrier
  - forcing
---

# `LandauDamping/Limit/Forcing/QuadDecomp.lean`

P22 moment-cancellation Layer C: `prop:P08-decomp` on the coefficient carrier — the identity that
closes `MATH-P22-moment-cancellation` by exit (a).

## Main definitions

- `momentDropTerm` — the `j`-th drop term of the moment Leibniz rule, as a coefficient field.
- `ShearCancelLicence` — P21's Bbeta5, its nine hypotheses bundled.
- `RegQuadLicence` — the five analytic licences of `eq:P08-decomp` (GATE P22-D branch (D-i)).

## Main theorems

- `Seps_eq_weightMulCoeff` — `FieldTrace.Seps` is multiplication by a real symbol, definitionally.
- `Seps_eq_sepsMoment_sub`, `sepsMoment_eq_Seps_add` — `eq:P08-vSeps-comm` and `eq:P08-vSeps`.
- `regQuadMoment_eq_Seps_add` — Step 1: the outer `S_eps` comes off the velocity weight.
- `momentDropTerm_apply`, `shearDot_dtMoment_eq` — `eq:P08-leibniz` through the lattice sum.
- `re_coeffPairing_shearMulCoeff_eq_comm` — `lem:P08-drift`(ii) at a `Limit.shearMulCoeff`.
- `re_coeffPairing_regQuadMoment_decomp` — `eq:P08-decomp`. The headline.
- `shearMulCoeff_eq_zero_of_field`, `shearDot_eq_zero_of_field`, `commCoeffW_eq_zero_of_field` — vanishing helpers for the three shear objects.
- `sepsMomentTerm_eq_zero`, `gevreyMul_eq_zero`, `shearCancelLicence_of_field_eq_zero` — vanishing helpers for the summand, the weighted datum and Bbeta5's bundle.
- `regQuadLicence_of_field_eq_zero` — the non-vacuity witness for the bundle.

## Mathematical role

`MATH-P22-moment-cancellation` said the exact cancellation "does not apply at `alpha != 0`". P21's
`Limit.re_inner_symbolB_shear_eq_re_inner_comm` is stated at an **arbitrary** coefficient field and
an arbitrary real weight — there is no multi-index in it at all — so it applies at every `alpha`.
What it does not apply to is `g := a alpha`. It applies at `g := sepsMoment eps a alpha`, and the
difference between those two instantiations is *exactly* the source's three error families. The
missing content was never a new cancellation; it is `prop:P08-decomp`, five rewriting steps:

1. `regQuadMoment_eq_Seps_add` (`eq:P08-vSeps`) — the outer `S_eps` off the velocity weight;
2. `coeffPairing_gevreyMul_realMul_symm` — `S_eps` to the first slot, at zero cost;
3. `Seps_eq_sepsMoment_sub` (`eq:P08-vSeps-comm`) — the weight restored inside `S_eps`;
4. `shearDot_dtMoment_eq` (`eq:P08-leibniz`) — the `1 + d` Leibniz split;
5. `re_coeffPairing_shearMulCoeff_eq_comm` — Bbeta5 at `g := w_alpha`.

## Compatibility notes

- **The sign of step 4 was recomputed from `Limit.dtMoment_apply`, not transcribed from either
  convention.** The landed definition carries `+ (beta j) . c_(beta - e_j)`; `eq:P08-leibniz`
  carries `- gamma_j`. The two are the same statement read in opposite directions (`v^gamma (Lh)`
  versus `L(v^gamma h)`), and this module states the repo's. `momentDropTerm` therefore enters with
  a `+`, and `eq:P08-decomp`'s `- V_alpha` becomes `+ Sum_j ...` here.
- **`0 < eps` is NOT a hypothesis** of `re_coeffPairing_regQuadMoment_decomp` or
  `regQuadLicence_of_field_eq_zero`, though the blueprint prints it. The decomposition is algebra
  on the definitions; positivity of `eps` is spent only inside symbol bounds, which are Layer A's
  and Layer D's business. Carrying it would make the statement strictly weaker.
- **`RegQuadLicence` carries five fields, not the blueprint's seven.** `habsQ` and `hfinQ` are
  Layer B's `habs` and the two `!= top` slots of `Limit.abs_re_shearMul_pairing_le`; they are
  consumed only where those *estimates* are invoked, which is Layer D, and the blueprint's own item
  D4 already prints them flat there. Bundling them here would also make the non-vacuity witness for
  the *identity* discharge claims that have nothing to do with the identity.
  `DEC-P22-quad-licence-packaging` records the decision.
- **`GATE-E` / `MATH-P10-shear-momentderiv` is not inherited.** Everything here is algebra on
  `sepsMoment` / `dtMoment` / `regQuadMoment`; nothing calls
  `Limit.iteratedCoordDerivX_regQuad` or `isVelocityMomentFamily_regQuadMoment`, so the
  term-by-term differentiation licence never enters.
- **`ShearCancelLicence`'s field list is a citation about Bbeta5's live signature**, and
  `re_coeffPairing_shearMulCoeff_eq_comm` is what makes the citation checkable: it applies Bbeta5
  through the bundle and would fail to elaborate if a field drifted.

## Page status

`production`. Zero `sorry`, zero custom axioms. The headline is conditional on `RegQuadLicence`,
which is exactly the class of standing analytic assumption the source makes silently, and which is
inhabited: `regQuadLicence_of_field_eq_zero` discharges all five fields at a vanishing field
coefficient, the same witness pattern as `Limit.regQuadComm_of_field_eq_zero` and with the same
live instance `Limit.regProfileSolution_of_zeroMode`. It is also discharged at a *constructed*
`Limit.RegProfileSolution` since the P22 Layer E landing, by
`Limit.regQuadLicence_of_solution` (`Limit/GlobalData/QuadSolution.lean`), which closed
`MATH-P22-quad-pairing-licences`.

## Downstream users

Layer D (`Limit/Forcing/QuadMain.lean`): `re_coeffPairing_regQuadMoment_decomp` is what turns
`eq:P08-main` at the true nonlinearity into the landed commutator estimate plus three error
families, each priced by `Limit.abs_re_shearMul_pairing_le`.

## Deferred tasks

- `RegQuadLicence` is discharged at a constructed `Limit.RegProfileSolution` since the P22
  Layer E landing (`Limit.regQuadLicence_of_solution`,
  `Limit/GlobalData/QuadSolution.lean`); register entry `MATH-P22-quad-pairing-licences` is
  **closed**. The bundle's only surviving hypotheses are `ass:P08-R`'s square-summability and
  `MATH-P08-Wreal`'s conjugate symmetry, both pre-existing registered licences.
