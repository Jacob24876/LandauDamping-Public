---
module_path: LandauDamping/RegularizedVP/ProfileGWP/Surfaces.lean
import_path: LandauDamping.RegularizedVP.ProfileGWP.Surfaces
namespace: RegularizedVP
dependency_layer: Kinetic
status: partial
source: p00-reg-vp-gwp
alignment:
  - label: lem:P00-field-bound
    declaration: mr1_field_WNinf_bound
    status: partial
    divergence: >
      The `L²` representative differs. The paper bounds the field by `‖f‖_{L²_{z,v}}`,
      the physical norm; the Lean bounds it by `mixedL2Norm a`, the `L²` norm of the
      mixed Fourier-coefficient field, because that is what the underlying P00A
      declaration proves. **No lemma in this repository identifies the two** -- doing
      so is the mixed Fourier–Plancherel isometry between the coefficient side and the
      physical phase-space `L²` element, genuine analytic content rather than a
      rename. So the surface keeps the native coefficient norm and the bridge is a
      recorded obligation. The bound itself, the constant's dependence and the
      quantifier order `(ε,T,N) → ∃ C → ∀ a → ∀ t` are the paper's.
  - label: eq:P00-field-bound
    declaration: mr1_field_WNinf_bound
    status: partial
    divergence: >
      The display of `lem:P00-field-bound`, with the same coefficient-versus-physical
      `L²` representative gap.
  - label: rem:P00-divfree
    declaration: aux3_divfree_identity
    status: proved
  - label: eq:P00-divfree
    declaration: aux3_divfree_identity
    status: proved
  - label: lem:P00-Smap
    declaration: aux1_smoothing_bound
    status: partial
    divergence: >
      A wrapper over the assumed bundle's A3 field, so the estimate is hypothesis
      rather than theorem; it is discharged by whatever instantiation furnishes the
      bundle, and Stage 7 furnishes none. Two further differences from the paper's
      statement. The paper gives **two separate bounds** on `‖S_ε h‖` and
      `‖𝒟ₜ S_ε h‖`, where the Lean carries their **sum** against one constant -- the
      sum form is equivalent up to a factor 2 and is what the consumers use, but it is
      not literally the display. And the paper's target is `X_*^{+m}` throughout,
      whereas the wrapper's `‖·‖` on the left is the `Xast d (M+m)` norm and on the
      right the `Xast d M` norm, which is the same content with the budget made
      explicit in the types. Note the label itself is a **correction**: the migration
      source's docstring cites `eq:P00-Seps-bd`, which exists in no tex in the intake
      corpus (Stage-7 recon finding, decision `Q4-A`).
  - label: lem:P00-product
    declaration: aux2_tame_product
    status: partial
    divergence: >
      A wrapper over the assumed bundle's A4 field. The paper reduces this to P03
      itself ("the only nonlocal analytic prerequisite"), so it is a hypothesis on
      both sides; the difference is that the paper names the external packet where the
      Lean names a structure field. A fully unconditional instantiation needs the
      P03 Gevrey-product-rule → `X_*` bridge, which the source defers to a separate
      packet.
  - label: eq:P00-product
    declaration: aux2_tame_product
    status: partial
    divergence: >
      The display of `lem:P00-product`, with the same externalization to P03. The
      paper's `C_*` is asserted independent of `ε` and `T`; the wrapper's witness is
      the bundle's `E.CP`, whose independence is whatever the instantiation supplies
      and is not asserted here.
  - label: prop:P00-local
    declaration: mr2_NL_locallyLipschitz
    status: partial
    divergence: >
      Conditional on the assumed bundle. This row covers the mapping and
      Lipschitz/growth clause; the local-solution clause is `mr2_localSolution` and
      the maximal clause is `mr2_maximalSolution` on the `Headline` page. The witness
      is `L = C·(1+R)` with `C` independent of `R`, which realizes the paper's affine
      form `L = C⁽¹⁾ + C⁽²⁾·R`; the surface keeps the existential-`L` form rather
      than exposing the affine structure.
  - label: eq:P00-lipschitz
    declaration: mr2_NL_locallyLipschitz
    status: partial
    divergence: >
      The Lipschitz display of `prop:P00-local`, bundle-conditional as above.
  - label: lem:P00-L2
    declaration: mr3_l2_skew_cancellation
    status: partial
    divergence: >
      Only the analytic core is carried: the exact vanishing of the quadratic pairing.
      The paper's full statement is the `L²` energy balance
      `½ d/dt ‖f_ε‖²_{L²} = −Re ⟨f_ε, F_ε·∇_v f⁰⟩`, whose `d/dt` half lives in
      `EnergyEstimates.lean` and is not restated here. Inherits L8's four gates
      (`ShiftedDivIBP`, `VDecayFlux`, `ZPeriodicLift`, `LiftL2Transport`), of which
      the `v`-decay one is flagged as a missing hypothesis by the migration source's
      own analysis. Since 2026-08-08 three of those gates carry a period parameter, and
      as of `P16b` item 34 MR3 carries it too rather than instantiating at `P = 1`:
      every lift arising in this development is `2π`-periodic (decision `D4` pins the
      character normalization), so the hardcoded `P = 1` made the surface satisfiable
      only at `z`-constant lifts. The parameter is inert in the proof, so this row is
      unchanged in content (`MATH-P08-drift-period-cover`).
  - label: eq:P00-L2-identity
    declaration: mr3_l2_skew_cancellation
    status: partial
    divergence: >
      The energy-balance display; as above, only its skew-cancellation core is
      formalized here, with L8's gates inherited.
  - label: eq:P00-L2-growth
    declaration: mr4_L2_ceiling
    status: partial
    divergence: >
      The `L²` Grönwall growth bound feeding the ceiling. Bundle-conditional, and
      conditional on the skew bridge `L2SkewBridgeData`. Bound to the **discharged**
      L9, so the migration source's `hGderiv` regularity seam does not appear in this
      surface.
  - label: prop:P00-continuation
    declaration: mr4_continuation_global
    status: partial
    divergence: >
      Bundle-conditional, and the `L²` ceiling is a hypothesis (`DEC-8`; see the
      `GlobalExistence` page). The paper's `T_ε^max = ∞` is realized as `Tmax = T` for
      arbitrary finite `T`, the finite-horizon form of the same conclusion. The bound
      is the paper's additive display verbatim, obtained from the sharper homogeneous
      form by real-arithmetic domination.
  - label: eq:P00-continuation
    declaration: mr4_continuation_global
    status: partial
    divergence: >
      The additive finite-interval display
      `(‖f_in‖_{X_*} + C)·exp(C·(1+‖f_in‖_{L²}))`, carried verbatim; same gating as
      `prop:P00-continuation`.
  - label: rem:P00-additive
    declaration: mr4_continuation_global_sharp
    status: partial
    divergence: >
      The remark observes that the additive constant inside the parenthesis of
      `eq:P00-continuation` "may be taken to be 0 if one keeps the sharper form" from
      the homogeneous Grönwall. That sharper form is what is actually proved here,
      `(1 + ‖f_in‖)·exp(C·T) − 1`. It is the homogeneous bound on `1 + ‖f‖` rather
      than on `‖f‖`, so the `1 +` and the `− 1` are the affine shift, not slack. Same
      gating as `prop:P00-continuation`.
tags:
  - regularized-vp
  - profile-gwp
  - packet-surface
  - field-bound
  - divergence-free
  - tame-product
  - landau-damping
---

# P00 — the packet-facing surfaces MR1–MR4 and AUX1–AUX3

The wrapper layer of the P00 capstone: each main result and auxiliary lemma restated under
its packet-facing name over the P00A/P00B declaration that proves it. Stage 7 slice 6.
**No analytic content is re-derived in this module** — every declaration is a binding, a
restatement, or one pure real-arithmetic domination.

## Main theorems

- `mr1_field_WNinf_bound` — **MR1**, the phase-space field `W^{N,∞}` bound, over
  `FieldTrace.pullbackField_WNinf_bound`.
- `mr1_baseField_WNinf_bound` — the un-pulled-back companion, over
  `FieldTrace.field_WNinf_bound`. The `N = 0` case is the field sup-bound the velocity
  estimate uses.
- `aux3_divfree_identity` — **AUX3**, `shiftedDivergence t (pullbackField ε W a t) z v = 0`,
  over `FieldTrace.shiftedDiv_pullbackField_eq_zero`. The `hdivfree` input of L8.
- `aux1_smoothing_bound` — **AUX1** (`lem:P00-Smap`), over the bundle's A3 field.
- `aux2_tame_product`, `aux2_field_Gevrey_bound` — **AUX2** (`lem:P00-product`), over the
  bundle's A4 and A1 fields.
- `mr2_NL_locallyLipschitz`, `mr2_isPicardLindelof`, `mr2_localSolution`, `mr2_uniformLocalExistence` — **MR2**, over L5, the Picard core and L6.
- `mr3_l2_skew_cancellation` — **MR3**, over L8.
- `mr4_continuationCriterion`, `mr4_L2_ceiling`, `mr4_continuation_global_sharp`, `mr4_continuation_global` — **MR4**, over L11/L12 and L9. The last is the paper's verbatim additive display, obtained from the sharp one by real-arithmetic domination.

## Mathematical role

The seam between the two packets. It is also where **Stage 5's field-trace work is
consumed**: `pullbackField_WNinf_bound` and `shiftedDiv_pullbackField_eq_zero` were slice
9's deliverables, and MR1 and AUX3 are their only consumers in the whole development — which
is the retrospective justification for building them.

## The `L²`-representative gap, recorded rather than papered over

MR1 measures its input in `mixedL2Norm a` — the `L²` norm of the mixed Fourier-coefficient
field — while the paper writes `‖f‖_{L²_{z,v}}` and the rest of the packet uses the physical
recovery `‖physRep h‖`. **No lemma in this repository identifies them.** The identification
is the mixed Fourier–Plancherel isometry between the coefficient side and the physical
phase-space element: genuine analytic content, not notation. So the surface keeps the native
coefficient norm, its two rows are `partial` with that stated, and downstream consumers
needing MR1's bound in the carrier norm must thread the bridge. Claiming those rows `proved`
would be the exact failure the fidelity record exists to prevent.

## Label correction (`Q4-A`)

`aux1_smoothing_bound` cites **`lem:P00-Smap`**. The migration source's docstring cites
`eq:P00-Seps-bd`, a label that exists in **no** tex in the intake corpus — found during the
Stage-7 recon by opening the citation rather than trusting it. It was the fourth such defect
in Phase 4 and the first found in a *source docstring* rather than in a blueprint table;
`AGENTS.md`'s "resolve a citation, don't read it" entry was extended to cover docstrings
because of it. The two ways this statement differs from `lem:P00-Smap` are on its row above.

## Labels deliberately not claimed

- `def:P00-Xast`, `eq:P00-Xnorm` — P00's restatement of the carrier and its norm. Already
  recorded against **P00B**'s `eq:P00B-Xast-carrier` / `eq:P00B-Xast-norm` on the
  `Carrier/Graph` page; claiming them again under the P00 slug would double-count one piece
  of Lean.
- `eq:reg-profile`, `def:P00-field`, `eq:P00-density`, `eq:P00-field-fourier`,
  `eq:P00-field-functional` — the definition chain of the regularized field. The Lean's field
  is the abstract bundle field `E.Feps`, deliberately not the concrete construction, so there
  is no declaration transcribing these **on this page**. `P16a` builds the concrete one:
  `eq:P00-field-functional` is now claimed against `RegularizedVP.FepsConcrete` on the
  `Concrete/Field` page.
- `ass:P00-potential`, `eq:P00-potential-decay`, `eq:P00-equilibrium` — the potential and
  equilibrium assumptions. They appear as hypotheses of MR1 (`hW` and its decay exponent) and
  as the bundle's `gradVf0 : Fin d → Xast d (M+m)`, not as transcribed statements.
- `eq:P00-lin-lip`, `eq:P00-quad-lip`, `eq:P00-Y-ode`, `rem:P00-product-note`,
  `rem:P00-bracket`, `eq:P00-regularizers`, `eq:P00-density-decay` —
  intermediate displays of proofs whose conclusions are claimed above; no declaration
  corresponds to them individually. (`eq:P00-parseval` left this list at `P16a`: it is claimed
  against `RegularizedVP.mixedL2Norm_coeffOfXast` on the `Concrete/Carrier` page.)

## Downstream users

`ProfileGWP/Headline.lean`, which assembles `mr4_continuation_global` with the
maximal-solution existence into the capstone.

## Compatibility notes

- Imports `LandauDamping.Base.FieldTrace` (the Stage-5 re-export shell) and
  `LandauDamping.RegularizedVP.GlobalExistence`.
- **Velocity-frequency re-typing.** The source's `Real.sqrt (latticeFreqSq k)` is this repo's
  `latticeNorm k` — the same real number, with the `Real.sqrt`-squaring side conditions
  removed. Same re-typing the Stage-3 Volterra pages record.
- **Namespace re-pointings.** `PDEGeometry` → `Geometry`, and the source's
  `FieldTrace.shiftedDivergence` → `CoordSobolev.shiftedDivergence` (Stage 5 moved it).
- `BoxTorusMixedL2Iso.physicalOf d M r s E.hr E.hs` → `E.physRep` and
  `BoxTorusMixedL2Iso.H_phys d` → `H_phys d` (`Q1-C`).
- **Verbatim port** of `PDE/Kinetic/RegularizedVP/RegularizedProfileGWP.lean` (the MR1–MR4 /
  AUX1–AUX3 wrappers) at TestProject tag `phase4-reference` (`d806e17`), Mathlib
  `5e932f97dd` (v4.29.1). One improvement: `mr4_L2_ceiling` binds to the **discharged** L9
  rather than the `hGderiv`-gated one, so the seam is absent from the packet-facing surface.
- `mr3_l2_skew_cancellation` suppresses the unused-variable linter, for the reason recorded
  on the `SkewCancellation` page: three of L8's hypotheses are subsumed by the IBP gate.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The `mixedL2Norm ↔ ‖physRep ·‖` carrier bridge remains an explicit obligation, recorded
  above and in the module docstring. It is not a register entry because it is a *consequence*
  of `DEC-7` (the physical recovery does not exist yet, so the isometry has nothing to be an
  isometry onto).
- All non-`proved` rows stay `partial` while the bundle is assumed.
