---
module_path: LandauDamping/Limit/CauchyRepair/UniqClass.lean
import_path: LandauDamping.Limit.CauchyRepair.UniqClass
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15a-cauchy-repair
alignment:
  - label: eq:P15a-uniqueness-class
    declaration: UnregClass
    status: partial
    divergence: "The source's class `U` is 'continuous into `X_low`, with `sup_{t<=T} E_t(u(t)) <
      infinity` on every finite horizon'; the Lean class replaces the Gevrey energy by the
      intermediate Sobolev order `p_mid = q_0 + d + 1` of `eq:P15-pmid` (which `E_t` dominates
      through `xlowNorm_le_enerFun`), it additionally carries the conjugate symmetry of `W-hat` and
      of the datum's zero-th moment, which `ass:P00-potential` does not supply (register entry
      `MATH-P08-Wreal`), and it carries the integer-order bookkeeping
      `hN : (N : R) = q_0 + 1`, which restricts the applied commutator estimate to integer `q_0`.
      Continuity in `t` is not asserted anywhere and is not used. Register entries
      `MATH-P15a-uniqueness-assembly`, `MATH-P08-Wreal`, `DEBT-P19-mid-order-class`. The
      regularity field `hareg` is FINITE-ORDER since 2026-09-06 (`C^{floor(m)+2}`, matching
      `FieldTrace.S3RegX floor(m)`'s own clause), which is a strict weakening of the class and
      hence not a narrowing of the source statement."
tags:
  - landau-damping
  - p15a
  - uniqueness
  - solution-class
  - licences
---

# `LandauDamping/Limit/CauchyRepair/UniqClass.lean`

`thm:P15a-uniqueness`' class `U`, and the analytic licences its assembly threads. The source states
uniqueness *in a class* — `rem:P15a-uniq-easy` says in as many words that `X_low`-membership alone
does not suffice — so a size/regularity hypothesis on each solution is **faithful, not a
weakening**. What must never come back is a field carrying the *equation*.

## Main definitions

- `unregDiffRhs` — `Limit.unreg_diff_hasDerivAt`'s right-hand side as a coefficient **field**:
  `F_alpha = -E[b_0-b'_0].(grad_v f0)_alpha - E[b_0-b'_0].(D_t b)_alpha - E[b'_0].(D_t(b-b'))_alpha`.
  Named because the energy identity pairs against it as a field while `unreg_diff_hasDerivAt`
  produces it pointwise.
- `ShearSummable` — fibrewise lattice summability of one shear product, exactly the `hsum` slot of
  `shearDot_vector_sobolevNormQ_le`. It is what makes a shear product *equal to* what it is written
  as: `shearDot` is a `tsum`, and a non-summable family sends it to Mathlib's junk value `0`.
- `CancelLicense` — `eq:P15a-exact-cancel`'s eight analytic licences plus the commutator's
  product-measure measurability, bundled at one order, one time, one field and one datum. These are
  `re_inner_sobolev_shear_eq_re_inner_comm`'s hypotheses verbatim, minus its `hconj` (which is *not*
  a licence but a consequence of conjugate symmetry and is derived from `UnregClass`).
- `UnregClass` — **blueprint item 41, `GATE-H4(beta)`**: the class `U`, as a bundle of *size*,
  *regularity*, *integrability* and *symmetry* statements about one `UnregProfileSolution`, indexed
  by that solution. Its regularity field `hareg` is **finite-order** (`C^{floor(m)+2}`) since
  2026-09-06; see the compatibility note.
- `UnregDiffLicense` — the pair-level analytic licences: ten `ShearSummable` fields (the three
  families `unreg_diff_hasDerivAt` needs for its `grad_v f0` term, the three for its two `D_t`
  terms, the two the difference shear and its moment split need, and the two the split produces) and
  one `CancelLicense` field.

## Main theorems

- `unregDiffRhs_apply` — the `rfl` that identifies the named field with
  `unreg_diff_hasDerivAt`'s pointwise value.
- `ShearSummable.summable_shearTerm` — the `j`-summed form, which is what
  `Limit.shearTerm`-shaped hypotheses ask for.
- `unregDiffRhs_eq_four` — the three-term right-hand side decomposed into the **four** terms the
  pairing estimate treats separately: the moment split (`Limit.shearDot_dtMoment_split`, blueprint
  item 42) isolates the top-order transport shear `E[a'_0].D_t h_alpha`, to which
  `eq:P15a-exact-cancel` applies, from a lower-moment remainder with no derivative on the data.
- `re_coeffPairing_shearDot_dtMul_eq_comm` — `eq:P15a-exact-cancel` in the pairing notation of
  `CauchyRepair/Pairing.lean`:
  `Re<<W^{q}g, W^{q}(Phi.D_t g)>> = Re<<W^{q}g, C-hat[g]>>`. Nothing more than
  `re_inner_sobolev_shear_eq_re_inner_comm` restated; named because the assembly rewrites with it
  inside a sum over multi-indices, where the unfolded `tsum`/`int` form is unreadable.

## Mathematical role

### `UnregClass` and its invariant

**Invariant, checked: no field of `UnregClass` mentions `HasDerivAt`, `unregQuad`, `gradVCoeff`, or
any right-hand side of `eq:unreg-profile`.** The class is indexed by a solution, so it cannot stand
in for one: every field is a statement about that solution's own data `U.a` and `U.f0`. This is the
whole difference from the superseded `CauchyDifferenceData`, whose `hdiff`/`hlin` fields *were* the
equation.

Keeping `gradVCoeff` out is not cosmetic and it cost one lemma. The assembly needs
`||(grad_v f0)_alpha^j||_{H^{q_0}}` finite and bounded; the class supplies instead the same data for
`f0-hat` itself, one Sobolev order higher, and `Limit.sobolevNormQ_gradVCoeff_le`
(`CauchyRepair/Streaming.lean`) closes the gap — the price of the bracket `grad_v` is exactly one
order, with no `t`-factor. Likewise the class carries its size and finiteness data **only** at the
intermediate order `p_mid = q_0 + d + 1` (`eq:P15-pmid`); `UnregClass.hfin1`/`hbound1` descend them
to `q_0 + 1` and `CauchyRepair/Order.lean` on to `q_0`.

### Two Sobolev orders, and why the second is a field

⚠ **Changed 2026-08-22 (P19 Layer B).** The class used to carry `hside`, the finiteness side
condition of `bareFieldCoeff_mode_sum_le` read at the commutator group's data order `P_w := q_0`;
with `hN` that is `gamma_W > d/2 + 1`, which is **false** at the three-dimensional Coulomb exponent
`d = 3`, `gamma_W = 1`, so the class — and with it `thm:P15a-uniqueness` — was vacuous there. The
repair pins that data order at the landed `Limit.pmidOf q0 d`, where the condition reads
`d/2 < d + gamma_W` and is the theorem `Limit.hside_pmidOf`. `hside` is therefore **deleted as a
field**, not widened, and `Limit.unreg_uniqueness_coulomb` is the instantiation certificate.
Register entry `MATH-P15a-uniqueness-coulomb`.

The price is that the class carries the background fibre bundle at **two** orders: `hS3` at `q_0`,
which `sum_shear_pairing_le` reads (its own side condition is at `N = 0` and has no `gamma_W`
threshold, and its route uses `q_0` both as data order and as output mode weight), and `hS3mid` at
`p_mid`, which `sum_comm_pairing_le` reads. Neither implies the other: `S3RegX q g` is a bundle of
`Integrable`/`MemLp` statements about every derivative of the *weighted* fibre, so changing the
weight's order changes every one of them, and `Order.lean`'s monotonicity lemmas cover
`weightedCoeffSq`/`sobolevNormQ`/`xlowNorm` and cannot cover it. `hL2` is carried at `p_mid` only —
the weight increases with the order, so the `q_0` form is the derived `UnregClass.hL2low`. Net
against the superseded field list: `-1` (`hside`), `+1` (`hS3mid`), unchanged at 17 fields. Register
entry `DEBT-P19-mid-order-class`.

### `UnregDiffLicense`, and why these are hypotheses

Every shear here is a `tsum` and every pairing a `tsum` of Bochner integrals, so the identities the
assembly performs — the bilinear splitting of the difference equation, the moment split, the exact
cancellation — are **false**, not merely unprovable, without pointwise summability: Mathlib's `tsum`
is `0` on the divergent branch, so both sides would take junk values independently.

Those licences are genuinely pair-level: each mentions the field coefficients of one solution
against the data of the other (e.g. `E[a'_0].(a_alpha - a'_alpha)`), so **none of them can be a
field of a single-solution class**. They are collected here with two properties that make the
resulting theorem non-vacuous rather than vacuous-in-spirit: they are all of the species this
repository already carries on landed statements (the five `Summable (shearTerm ...)` slots of
`unreg_diff_hasDerivAt`, the two of `shearDot_dtMoment_split`, the eight analytic slots of
`re_inner_sobolev_shear_eq_re_inner_comm`, and the `hFubini`/`hint` slots of
`Limit/Profile/Mild.lean`) and **not one of them is the conclusion of anything**; and they are
jointly satisfiable and are discharged in this packet, at the stationary homogeneous family
(`CauchyRepair/UniqWitness.lean`).

## Downstream users

`CauchyRepair/UniqData.lean` (the class's order-`q_0` projections and the difference family's data),
`CauchyRepair/Uniqueness.lean` (items 43-45) and `CauchyRepair/UniqWitness.lean` (item 46, which
constructs both bundles).

## Compatibility notes

- **`hareg` is finite-order since 2026-09-06** (`MATH-R9-limit-class-membership` item (b1)). It
  read `ContDiff R infinity` of the zeroth fibre; it now reads `ContDiff R (floor(m) + 2)`,
  matching `FieldTrace.S3RegX floor(m)`'s own regularity clause exactly — the `+2` is that
  bundle's Clairaut budget. The class is thereby strictly weaker, so nothing downstream of it
  becomes less true, but two consequences travel with the change and are recorded rather than
  hidden. (i) The naming identity of a **difference** is now
  `Limit.diff_isVelocityMomentFamilyOn`, on the retained range `multiIndexLeDeg d floor(m)`, in
  place of the full-range `diff_isVelocityMomentFamily`: `CoordSobolev.iteratedCoordDerivX` is
  total, so `d^alpha(f - g) = d^alpha f - d^alpha g` needs the regularity, and finite regularity
  buys it exactly on the retained range. (ii) Five landed estimates were correspondingly widened
  from `IsVelocityMomentFamily` to `IsVelocityMomentFamilyOn (multiIndexLeDeg d floor(m))` —
  `bracket_rpow_mul_norm_bareTrace_le`, `bareFieldCoeff_l1_le_xlowNorm`,
  `bareFieldCoeff_l2_weighted_le_xlowNorm`, `bareField_modeSums`, `sum_shear_pairing_le` — which
  is a strict generalization of each (`Limit.isVelocityMomentFamilyOn_of_full` converts) and is
  all their common trace step `FieldTrace.fiber_sup_le_moment_sum_on` ever read. Every conclusion
  is unchanged. The motive is that the `epsilon`-limit fibre is finitely differentiable and never
  known to be smooth, so the old field was unsatisfiable there at any budget; it is now supplied
  outright by `Limit.EpsilonLimitSetup.contDiff_limitCoeffRep`.
- **Disclosure, and it corrects the blueprint.** The blueprint's item 41 threads the analytic
  licences "from `CU`/`CU'`". That is not possible for the cross terms, and register entry
  `MATH-P15a-uniqueness-assembly` is updated to say so: the class carries size and regularity, and
  the *pair* carries the licences. Deriving the eight cancellation licences from the class's size
  data is a genuine (and priced) piece of analysis — it needs fibre-`L^2` bounds, a Cauchy-Schwarz
  in `eta` and a weighted `l^1` mode sum — and it is **not** done here.
- **Divergences from the blueprint's displayed item-41 field list, all disclosed.** (a) `hf0` is
  replaced by `hf0meas`/`hf0fin`/`hf0bound` about `U.f0` rather than about `gradVCoeff U.f0`, so that
  `GATE-H4(beta)`'s invariant holds literally; the `gradVCoeff` data is derived. (b) `hmeasfib` is
  dropped: it is derivable from `UnregProfileSolution.hmeas` through
  `CylinderFourier.aestronglyMeasurable_slice_of_coeffMeasure`
  (`UnregProfileSolution.measFibre`). (c) `hl1L2` is dropped: the mixed-norm factors are controlled
  by `l1L2Norm_le_sobolevNormQ` at `p := q_0 > d/2` from the class's own finiteness. (d) `hfin` is
  carried at the intermediate order `p_mid` only, the `q_0+1` and `q_0` forms being derived. (e) One
  exponent condition is **added** — `hN` — which the blueprint does not list; it is the applied
  commutator estimate's own, recorded on `commCoeff_bound_at_background`. (P19 Layer B deleted a
  second, `hside`; see above.) (f) `hsum` is not a class field at all: it is `UnregDiffLicense`'s ten
  fields, for the reason above.
- **`CancelLicense` has a ninth field the blueprint does not mention**, `hcommmeas`: `commCoeff` is
  a `tsum`, and a Banach-valued `tsum` is not measurable unconditionally at this Mathlib version —
  the same disclosure `Limit.aestronglyMeasurable_shearDot` already carries for the shear. It holds
  identically at `E = 0`.
- **`unregDiffRhs`'s definition uses `(b - b') 0` where `unreg_diff_hasDerivAt` writes
  `b 0 - b' 0`.** The two are definitionally equal (`Pi.sub_apply` is `rfl`), and the family form is
  what the estimates' `a 0` slot produces; `unregDiffRhs_apply` is the `rfl` bridging them.

## Deferred tasks

- `MATH-P15a-uniqueness-assembly` is narrowed, not closed: the eight cancellation licences of
  `CancelLicense` and the ten `ShearSummable` fields are carried as hypotheses rather than derived
  from `UnregClass`'s size data. Discharged at the stationary family; not derived in general.
- `MATH-P08-Wreal` gains its second live consumer here: `hWconj`/`hbconj` feed
  `Limit.bareFieldCoeff_conj` inside `re_coeffPairing_shearDot_dtMul_eq_comm`, so the entry's two
  facts are now consumed by a chain that reaches a labelled source statement.
