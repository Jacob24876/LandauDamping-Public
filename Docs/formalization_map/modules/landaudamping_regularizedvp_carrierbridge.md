---
module_path: LandauDamping/RegularizedVP/CarrierBridge.lean
import_path: LandauDamping.RegularizedVP.CarrierBridge
namespace: RegularizedVP
dependency_layer: FunctionSpaces
status: partial
source: p00b-xast-continuation
alignment:
  - label: lem:P00B-base-domination
    declaration: base_norm_domination
    status: partial
    divergence: >
      The left inequality `‖h‖_{L²} ≤ ‖A₀h‖` is a **hypothesis** here rather than
      a theorem -- it is the physical recovery's domination, supplied as the
      argument `hdom` (Stage-7 sign-off `Q1-C`, bundled in slice 3 as
      `ImportedRegularizedEstimates.physRep_dominated`). The migration source
      *proves* it, since `BoxTorusMixedL2Iso.physicalOf_two_sided` is a theorem
      over a concrete Gevrey multiplier calculus, so this is a weakening
      introduced by the migration and not inherited from P00B.
      **`DEC-7` stays open.** `P16a` Layer C supplies a *term* for the recovery --
      `Concrete/Recovery.lean`'s `physicalOf`, the plain inclusion `A₀` -- so `hdom`
      is dischargeable, but the operator is not the source's `m(D)⁻¹`, and the
      `partial` row against `physicalOf_two_sided` on the
      `landaudamping_regularizedvp_concrete_recovery` page records that. The
      inverse-multiplier version was landed on 2026-08-21 and reverted the same day
      (it makes the quadratic skew bridge unsatisfiable); see `DEC-7` for the
      account. *This* row would stay `partial` in any case, because this module's
      statement is deliberately the one over an abstract `physRep`, which is what
      the bundle field consumes and what keeps the bridge usable by any
      instantiation.
      Two further points of difference -- the source's statement is uniform over
      all admissible Gevrey parameters `(r, s)` with `0 < r` and `s ∈ Ioc 0 1`,
      whereas this one is about whichever single recovery map is supplied; and the
      right inequality together with the positive-definiteness clause
      `‖h‖ = 0 → h = 0` are proved outright, the latter needing no hypothesis at
      all.
  - label: lem:P00B-base-domination
    declaration: opNorm_physRep_le_one
    status: partial
    divergence: >
      The lemma's final clause, "the embedding `X_* ↪ L²_{z,v}` is continuous with
      operator norm at most 1". Same hypothesis-shaped weakening as the row above
      (the recovery is data). Note this clause is *stronger* than what the
      migration source can state: its `physicalOf` is an unbundled function, so it
      has no operator norm -- bundling the recovery as a CLM (`Q1-C`) is what makes
      the clause expressible.
tags:
  - regularized-vp
  - xast-carrier
  - base-domination
  - physical-recovery
  - operator-norm
  - landau-damping
---

# The physical carrier, and two-sided base-norm domination (L1)

The physical space `H_phys d = L²(μ_phys)` over the mixed phase space, and
`lem:P00B-base-domination` stated over an abstract physical recovery
`physRep : Xast d M →L[ℂ] H_phys d`. Stage 7 slice 2; the last module before the
hypothesis bundle arrives.

## Main definitions

- `H_phys` — the **physical carrier** `CylinderFourier.CylinderL2 d d`, the space in
  which the source's `‖h‖_{L²_{z,v}}` is measured. Distinct from the carrier
  `Xast d M = L²(μ_M)`, which weights by `P_M`; the two coincide only at `M = 0`.
  **P16a item 2** restated it from `Lp ℂ 2 (volume : Measure (ZV d))` to the base repo's
  `CylinderL2 d d`; see `hPhys_eq_cylinderL2` and *Compatibility notes*.
- `instIsScalarTowerHphys` — the companion of `instIsScalarTowerXast`: compatibility of the
  real and complex scalar actions on the physical carrier. Needed because
  `ContinuousLinearMap.restrictScalars ℝ` requires `LinearMap.CompatibleSMul` on **both**
  domain and codomain, which is what the `hGderiv` discharge in slice 5 goes through.
  Proved rather than forwarded (Mathlib has it for neither `Lp` nor a general `ℂ`-normed
  space), and deliberately scoped to this carrier rather than declared for every `ℂ`-normed
  space, which would collide with types carrying an independent `ℝ`-module structure.

## Main theorems

- `hPhys_eq_cylinderL2` — **P16a item 2.** `H_phys d = CylinderFourier.CylinderL2 d d`, by
  `rfl`. Unlike `Gevrey/CarrierDomination.lean`'s `cylinderL2_eq_physical` — kept there as
  the record of the trap — this is `rfl` about the space `Aalpha` and `physRep` *actually*
  take values in. It is the identification register entry `MATH-torus-instance` was open for.
- `base_norm_domination` — **L1** (`lem:P00B-base-domination`,
  `eq:P00B-base-domination`). For every carrier element `h`:
  `(‖physRep h‖ ≤ ‖Aalpha d M 0 h‖ ∧ ‖Aalpha d M 0 h‖ ≤ ‖h‖) ∧ (‖h‖ = 0 → h = 0)`.
  Both inequalities exact, constant `1`. The left one is the hypothesis `hdom`; the
  right one is `norm_Aalpha_le` at `α = 0`, which is where `zero_mem_Aindex` (the
  source's "since `M ≥ 0` we have `0 ∈ 𝒜`") enters; positive-definiteness is the
  carrier's own `norm_eq_zero`.
- `opNorm_physRep_le_one` — the lemma's **final clause**: `‖physRep‖ ≤ 1`. Chaining the
  two inequalities gives `‖physRep x‖ ≤ ‖x‖` pointwise, and `opNorm_le_bound` closes it.
- `norm_physRep_le` — the pointwise form `‖physRep x‖ ≤ ‖x‖`, with the middle quantity
  eliminated. The shape the later `L²`-energy arguments want.

## Mathematical role

Supplies the two facts the rest of Stage 7 needs about the physical side: that the
carrier norm controls the physical norm (so a carrier-level bound is a physical bound),
and that the carrier norm is a genuine norm. Positive-definiteness is what
Picard–Lindelöf needs in slice 4; the domination is what turns the slice-6 `L²` Grönwall
bound into a statement about the physical solution.

## Why `status: partial` rather than `production`

Corrected at the stage close; this page read `production` through slices 2–6. The
criterion is the one stated on the `Field` page: a module is `production` when it assumes
nothing, and `partial` when its mathematical content is conditional on an undischarged
hypothesis — the blueprint's §4 rule for this block, which is where such hypotheses live.
The Lean here is complete and `sorry`-free, but **every theorem in the module takes the
physical recovery `physRep` as data and its domination `hdom` as a hypothesis**, so all
three results are conditional. That is the `Q1-C` weakening, and it is the one place
Stage 7 assumes something its own migration source proves — precisely the thing the
sign-off required be visible rather than softened.

The distinction from slice 1 is real, not a technicality. `Carrier/{Weight,Graph}` also
carry `partial` rows, but those record a *representation* divergence (the
`g`-parametrization absorbs the Gevrey multiplier); nothing there is conditional, the
carrier is constructed and its Hilbert instances are theorems. Those two pages stay
`production` correctly. This one does not: the page status flips to `production` at
Stage 7.5 (`DEC-7`), in the same commit as the `alignment:` rows below.

Note that page-level `status` and row-level `status` answer different questions — module
maturity versus fidelity to the source — and the repo has other `production` pages
carrying `partial` rows (`Volterra/DensityDecayTransfer/DecayTransfer` is `production`
with 6 of 6 rows `partial`). Those are representation and scope divergences, the slice-1
case. A conditional *theorem* is the different thing, and it is what this status records.

## Why the physical recovery is a parameter, and what that costs

In the `g`-parametrization the carrier element is `g = m(D)h`, so recovering the physical
`h = m(D)⁻¹g` needs the Gevrey multiplier — which Stage 7 does not construct, by
design (the whole point of the parametrization is that no multiplier calculus is
required). Sign-off decision `Q1-C` therefore carries the recovery as data: a continuous
linear map plus its domination hypothesis, which slice 3 makes into the
`ImportedRegularizedEstimates` fields `physRep` / `physRep_dominated`. This module states
L1 over them as plain arguments so the bridge does not have to wait for the bundle; the
blueprint orders slice 2 before slice 3 for reading, not for dependency.

**The cost, stated plainly.** The migration source *proves* what is assumed here. Its
`physicalOf` is built from a concrete mixed-Fourier multiplier calculus and
`physicalOf_two_sided` is a theorem. So the `partial` rows above record a weakening
introduced by *this migration*, not one inherited from P00B — which is why the
divergence sentences say so in those words. `P16a` supplies a recovery *term* — the plain
inclusion `A₀` — so nothing downstream is conditional on `physRep` existing; what is not
supplied is the source's `m(D)⁻¹`, and `DEC-7` stays open for exactly that.

**What the bundling buys, and why the trade was taken.** Because `physRep` is a
`→L[ℂ]` rather than a bare function, every later consumer gets its linearity and
continuity for free. That is what discharges `hGderiv` in slice 5 (from
`physRep.hasFDerivAt.comp` plus `map_add`) and `hL2ceil` in slice 6 — two of the four
hypothesis-shaped debts in the staging plan's §0(f) table, both of which the source Lean
left undischarged. The generalized form of that observation is recorded in the staging
plan: *an undischarged hypothesis whose content is "the object is as regular as its own
construction makes it" is usually a bundling gap, not mathematics.*

There is also one clause where the migration is strictly **stronger** than its source:
`opNorm_physRep_le_one`. The source's `physicalOf` is unbundled and therefore has no
operator norm at all, so its Lean cannot state the lemma's final sentence; here it is a
two-line consequence.

## Downstream users

`LandauDamping/RegularizedVP/Field.lean` (slice 3), which turns the two arguments into
bundle fields and re-exports L1 over them; the `L²` energy chain in slices 5–6 through
`norm_physRep_le`. `H_phys` is used by every module from slice 3 onward.

## Compatibility notes

- Imports `LandauDamping.RegularizedVP.Carrier.Graph` only.
- `H_phys` was `BoxTorusMixedL2Iso.H_phys` verbatim. The source's surrounding
  apparatus — the box carrier `H_box = MixedFourierL2Spaces.L2zv d`, the linear
  isometry `J : H_phys ≃ₗᵢ[ℂ] H_box`, and the two `local instance` declarations that
  reconcile `UnitAddCircle`'s Haar and Lebesgue measures — is **not** ported, and after
  P16a it never will be: it exists only to build `physicalOf` via a *box* Plancherel, and
  when `physicalOf` *was* built as `m(D)⁻¹` it was built torus-natively in
  `Concrete/Recovery.lean` off `AnalysisBase`'s cylinder Plancherel, which imports no
  `PeriodicBox` module at all. That re-measurement stands — the ~12,543-line figure `DEC-7`
  deferred on was about the source's route — even though the multiplier recovery was then
  reverted for an unrelated reason.
- **P16a item 2 — `H_phys d` is now `CylinderFourier.CylinderL2 d d`.** It was
  `Lp ℂ 2 (volume : Measure (ZV d))`, whose `volume` resolved to Mathlib's
  `AddCircle.measureSpace 1` rather than `CylinderFourier`'s scoped `⟨haarAddCircle⟩`, so it
  was *not* the space the field-trace layer works in even though `ZV d` and `Cylinder d d`
  are the same `abbrev` (register entry `MATH-torus-instance`, closed). `Carrier/Weight.lean`'s
  `muPhys` makes the two literally equal; no statement or proof in this module changed.
- `base_norm_domination` restates
  `PDE/Kinetic/RegularizedVP/BaseNormDomination.lean`'s theorem of the same name with
  `BoxTorusMixedL2Iso.physicalOf d M r s hr hs` replaced by the abstract `physRep`, and
  the four Gevrey-parameter binders `(r s : ℝ) (hr : 0 < r) (hs : s ∈ Set.Ioc 0 1)`
  dropped — they parameterize the multiplier, which is now inside `physRep`. The proof
  term is otherwise the same pairing, with `hdom h` in place of the imported
  `physicalOf_two_sided`.
- The source's placement note (L1 lives outside `XastSpace.lean` because
  `BoxTorusMixedL2Iso` already imports it, so proving L1 there would cycle) does not
  transfer: there is no cycle here. This module exists because `H_phys` is a new object
  at this point in the chain, and it is the natural home for the statement that relates
  the two carriers.
- TestProject tag `phase4-reference` (`d806e17`), Mathlib `5e932f97dd` (v4.29.1).

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- `DEC-7`: the source's `m(D)⁻¹` recovery. **Open**, and out of scope for the P16 packet
  rather than awaiting more work: building it here is what made the quadratic skew bridge
  unsatisfiable, and nothing downstream consumes the Gevrey structure. `hdom` is
  dischargeable today at the plain inclusion (`Concrete/Recovery.lean`), so the rows above
  are a fidelity record and not a hole in the chain.
