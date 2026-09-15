---
module_path: LandauDamping/Limit/EpsilonLimit/Instance.lean
import_path: LandauDamping.Limit.EpsilonLimit.Instance
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: p15-epsilon-limit-scattering
tags:
  - epsilon-limit
  - inhabitation
  - r8
---

# `EpsilonLimitSetup` from the constructed regularized scale family

## Main definitions

- `epsilonLimitSetupOf` — the epsilon-limit bundle at a scale family whose positive-scale members share one equilibrium and one initial datum.

## Main theorems

- `tendsto_xlowNorm_initial_diff_of_common_datum` — the bundled `hdata` condition is identically zero, hence free, at a family with a common datum.
- `exists_regProfileSolution_f0` — a regularized profile solution carrying a prescribed spatially homogeneous equilibrium exists at every scale.
- `exists_regProfileFamily_of_classes` — the scale-indexed family from the admissible classes, pinned at `f0` and `f_in` and retaining each positive-scale member's local solution/RHS Gevrey envelopes.
- `epsilonLimitSetupOf_W` — the bundle's potential is the given one.
- `exists_epsilonLimitSetup_of_classes`, `exists_epsilonLimitEquationSetup_of_classes` — the bundle and its equation extension from the admissible classes, with the pinning conclusions. Both return the constructed scale family and carry only `Limit.RegClassResidual` as an implication at that family. `Limit.RegEnergyInput` and retained RHS interval integrability are derived from its local envelopes. The residual constant `M` is bound inside the existential after the family.
- `exists_epsilonLimitEquationSetup_of_family` — the same equation bundle at a GIVEN scale family `S` rather than at a `Classical.choose` witness, so that P14's bundle (and hence `thm:MV`'s field display) is carried at the same family the horizon carrier of `Limit/EpsilonLimit/GlobalAssembly.lean` is built from. `Limit.RegEnergyInput` and the `regProfileRhs` interval integrability are derived here from `hSgev` and the class, exactly as in the `_of_classes` form; only the `eps`-uniform `Limit.RegClassResidual` is an antecedent. Its conclusion is the `_of_classes` inner conclusion verbatim.

## Mathematical role

Answers the constructive half of `MATH-R8-epsilonlimitsetup-inhabitation`: before this module no
declaration in the tree built a `Limit.EpsilonLimitSetup`, so every theorem of the epsilon-limit
layer was a statement about a bundle whose provenance was unrecorded.

Six of the bundle's ten fields are discharged outright: the scale family `S` (from
`Limit.exists_regProfileSolution_globalData13_unconditional` at the positive scales and
`Limit.regProfileSolution_of_zeroMode` at the nonpositive ones, so that the family is total in the
scale while every member carries the same equilibrium), the difference licence `L`
(`Limit.regDiffLicense_of_class`), `hf0`, `hT0`, `hconst`, and — the substantive one — `hdata`.
`hdata` is the `t = 0` Cauchy condition, and it is **not an estimate at this family**: every
positive-scale member takes the same datum `f^in` at every velocity-moment order, so the quantity
it measures is identically zero on `positiveScalePairs`.

## Compatibility notes

**What is NOT discharged, and why.** The class field `C` demands
`Limit.RegClass P eps W q0 T M C_W gamma N (S eps)` at **one and the same `M`** for every positive
`eps`. Three obstructions stand between the landed theory and that clause, and they are why `hres`
is a hypothesis here:

1. *Epsilon-uniformity of `M`.* The construction's own a-priori control is `Limit.barrierHi`,
   whose rate `Limit.barrierRate` is documented as `Sigma_eps * C_fld * Nbar * (1+sigma) * eps^{-1}`
   and whose value therefore grows like `e^{C/eps}` as `eps -> 0`. The epsilon-free budget is
   P14's (`Limit.global_bound_of_classes`, whose `C_HL` is uniform over all bundles by
   `LandauDamping.global_bound_uniform` and whose remaining constants are built from `C_W`,
   `kappa0`, `gammaRes`, `C_*` and `P` alone).
2. *Moment range.* That epsilon-free budget lives on the retained range `|alpha| <= floor m`
   (`Ener_eps` sums over `multiIndexLeDeg d (Nat.floor P.m)`), whereas `RegClass.henerTop`,
   `RegClass.hL2Top` and `RegClass.hfinTop` ask for it through `|alpha| <= floor m + 1`.
3. *Time range.* `RegClass.hS3`, `hS3mid`, `hL2`, `hL2Top`, `hfin` and `hfinTop` are stated
   at **every real** `t`; clauses 5-7 of `Limit.exists_regProfileSolution_globalData13_unconditional`
   supply their analogues on `Set.Ici 0` only, and at the Gevrey weight
   `sobolevGevreyWeight (P.sigma+1) (lam P tau) P.s` rather than at `RegClass`'s bare Sobolev
   weights.

`Limit.RegClassResidual` (`Limit/RegCauchy/Nonvacuous.lean`) is the landed record of exactly this
gap, and this module spends it in that shape rather than inventing a new one.

Everything `Limit.exists_regProfileSolution_globalData13_unconditional` discloses travels into both
`_of_classes` theorems unchanged.

### Re-measured 2026-09-05 — items 2 and 3 above are largely convention, and the list was incomplete

The list of three is kept above as written because it is what the module docstring said and what the
register recorded; it is corrected, not replaced, here. See
`MATH-R8-epsilonlimitsetup-uniform-regclass`, corrections (2')-(5'), for the measurements.

- **Item 2 is an instantiation artefact for the two *qualitative* fields.** The glue theorem
  `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional` states its Gevrey
  conjunct at an *arbitrary* `Pp : LDParameters d`, so reading it at `Limit.extraMomentParameters P`
  returns the three `GlobalData13` clauses on `multiIndexLeDeg d (floor m + 1)` at the same weight
  and the same constructed solution: `Limit.exists_regProfileSolution_globalData13_extraMoment` and
  `Limit.exists_regProfileSolution_topMoment_L2_fin` (`Limit/GlobalData/SolutionTop.lean`), landed.
  `RegClass.hL2Top` and `RegClass.hfinTop` are therefore in hand. Only the *numerical*
  `RegClass.henerTop` survives item 2, and it survives for the reason below.
- **Item 3's time range is a convention, and it is now PAID.** A complete census of the tree found
  no consumer that applies any all-time `RegClass` field at a time that could be negative, so
  `RegClass` and `RegClassResidual` now state every non-horizon field on `Set.Ici (0 : R)`. This is
  a hypothesis weakening; its only cost was threading `0 <= t` through the intermediate
  declarations of `RegCauchy/{Rem,Lin,RemAssembly,CrossScaleMoment}.lean`, `RegLicence/Pair.lean`
  and the `EpsilonLimit` pointwise files. Nothing mathematical stood here.
- **Item 3's weight mismatch is `Limit.pmidAdmissible`, and `hS3`/`hS3mid` are now PAID.** `hfin`'s
  Gevrey conjunct and `hfinTop` match the construction's weight exactly; `hfin.1`, `hL2` and
  `hL2Top` follow from `Limit.sobolevWeight_le_sobolevGevreyWeight` under
  `pmidOf q0 d <= P.sigma + 1`, which is the landed `Limit.pmidAdmissible`. The two `S3` fields
  needed no multiplier lemma at all: the intermediate order `p_mid = q_0 + d + 1` is exactly one
  Cauchy-Schwarz order above `q_0`, so `hS3` follows from `hL2` outright and `hS3mid` from `hfin`'s
  Gevrey conjunct under `Limit.s3Admissible` (`Limit/RegLicence/S3Fibre.lean`). Both left
  `RegClassResidual` and became slots of `Limit.regClass_of_globalData`, filled here by
  `Limit.s3RegX_low_of_regClassResidual` and `Limit.s3RegX_mid_of_regClassResidual`; the two
  `_of_classes` theorems accordingly ask for `s3Admissible P q0` in place of `q0Admissible P q0`.
- **The list was missing an item, and that item is now PAID.** Correction (4') recorded that
  `RegClassResidual.hbconj` is verbatim the `hcconj` licence of `Limit.global_bound_of_classes`
  (`DEC-P23-headline-licences`), which `MATH-P08-conjsym-open` priced as blocked on a missing
  Mathlib lemma, and concluded that `hres` could not be made unconditional at all. The same
  correction offered a lead saying the attribution might be too pessimistic, and it was.
  `MATH-P08-conjsym-open` is the *equivalence* "real a.e. iff conjugate-symmetric transform";
  `hbconj` is bare conjugate symmetry of one constructed object, and it propagates from the datum
  by ODE uniqueness — `Limit.regProfileRhsZero_conjRefl` is the equivariance of the order-`0`
  vector field and `Limit.duhamel_unique_long` identifies the reflected solution with the original.
  That is `Limit.conjSymmetric_of_duhamel`, bridged to the horizon family by
  `Limit.conjSymmetric_glue_of_horizonFamily` (`Limit/GlobalData/ConjSym.lean`), and it is now
  clause 12 of `Limit.exists_regProfileSolution_globalData13_unconditional`, at **every real time**
  — exactly `hbconj`'s own range. Consequences: `Limit.exists_globalData_of_classes` and
  `Limit.global_bound_of_classes` no longer carry `hcconj` at all (three licences remain), and this
  module hands `hbconj` to `hres` rather than asking for it. **`MATH-P08-conjsym-open` itself is
  untouched** — nothing beneath clause 12 mentions a Fourier conjugation law.
- **`M` was a universally quantified binder here and is now existentially bound.** The budget
  produces one specific value, and `AGENTS.md`'s constant convention says a constant uniform in
  `eps` is bound outside the quantifier: `hres : ∃ M, ∀ eps, …`. `CRem` and the `hconst` inequality
  went with it — the bundle is built at `regRemConst d P q0 M C_W gamma N` itself — and the
  conclusions no longer pin `Dset.M`. This is correction (5') of the register entry, paid.

### Re-measured 2026-09-05 (later) — the pinned-solution quantifier is narrowed, and no uniqueness theorem was needed

Correction (8') of `MATH-R8-epsilonlimitsetup-uniform-regclass` recorded a structural obstacle: the
analytic licences of both `_of_classes` theorems were quantified over an **arbitrary**
`S : RegProfileSolution P eps W` satisfying only the pinning conditions, whereas every epsilon-free
budget in `Limit/RegLicence/Numerical.lean` holds at a solution the construction *builds*. It priced
the repair as needing uniqueness for `eq:reg-profile` at every velocity moment.

Correction (8'') withdraws that pricing and it is executed here. Two measurements:

- **The moment hierarchy agrees for free.** `RegProfileSolution.hvel`'s defining equation
  (`Limit/Profile/Solution.lean`) is a literal function equality
  `a t alpha = I^|alpha| * iteratedCoordDerivX alpha (a t 0)`, so any two solutions agreeing at
  order `0` agree at every retained moment automatically. There is no separate multi-moment
  uniqueness fact to prove.
- **No consumer ever needed the arbitrary-`S` generality.** Both proofs applied the hypothesis at
  exactly one solution, the family `Limit.exists_regProfileFamily_of_classes` returns.

So the quantifier is narrowed rather than a uniqueness theorem commissioned. Both theorems now
return that family, together with its pinnings and the three construction outputs a caller needs to
discharge the residual at it (smooth order-`0` fibres, full velocity-moment naming, order-`0`
conjugate symmetry), and state the bundle as an implication at it:

    exists S, (pinnings of S) and forall M, (residual at S) -> (energy input at S) -> exists Dset, ...

This is a pure **hypothesis weakening** — strictly less is asked of a caller — and it is what makes
`Limit/RegLicence/Numerical.lean`'s budgets admissible in principle at all. `Limit.duhamel_unique_long`
is not used and is not needed.

## Downstream users

`Limit/EpsilonLimit/Nonvacuous.lean`; any future packet that wants an epsilon-limit statement at a
constructed rather than an assumed bundle.

## Deferred tasks

`MATH-R8-epsilonlimitsetup-uniform-regclass` — discharge the rest of the residual. Its corrections
(3'), (3''), (4'), (5'), (1'), (2''), (6') and (8'') are paid (`hbconj` proved, `M` bound inside the
existential, the time range restated on `Set.Ici 0`, `hS3`/`hS3mid` derived, all six `M`-carrying
fields at a scale-free constant, and now the pinned-solution quantifier narrowed to the constructed
family). What survives is `Limit.RegClassQual`'s remaining fields proved at that family
(`MATH-P15D-regclass-globaldata`) — three of its four moment-dependent fields, `hL2`, `hL2Top` and
`hl1L2`, were paid on 2026-09-05 in `Limit/RegLicence/QualFibre.lean`, and the fourth, `hint`, was
**deleted** the same day from `RegClass`, `RegClassResidual` and `RegClassQual` alike as redundant
at the only index any consumer spends (`Limit.RegClass.hint_zero_at`,
`Limit/RegLicence/Class.lean`), leaving `hf0` and `hf0meas` — `Limit.RegEnergyInput`, the three
`DEC-P23-headline-licences` licences, and the closure window (7'). Until those are discharged no
headline may report the epsilon-limit results as unconditional. The "not reachable while
`MATH-P08-conjsym-open` stands" sentence of correction (4') is **withdrawn**: that entry never
blocked this instance.

**Not done here, and measured rather than estimated: the closure-window cutoff (7').** The user's
2026-09-05 decision is to give `Limit.EpsilonLimitSetup` an `eps_max` field with `C`, `L` and
`henergy` read on `Set.Ioc 0 eps_max`. That change cannot be confined to `Setup.lean`: the field's
shape is what every consumer applies, and there is no way to manufacture a total class family from a
windowed one, because `RegProfileSolution P eps W`'s type depends on `eps` (no reindexing moves a
solution across scales) and no `RegClass` is available above the window. Counted over
`Limit/EpsilonLimit/` and `Limit/RegCauchy/`: **83 class-family application sites in 20 files**, 18
`L`/`henergy` sites, and 49 occurrences of `Limit.regXlowPoint`, whose own definition
(`Limit/EpsilonLimit/Existence.lean`) branches on `0 < eps` and would have to branch on window
membership instead. `Limit.IsClosedFiniteMomentEquationOn`'s witnessing sequence
(`Limit.positiveScaleSeq`) would also have to be re-chosen inside the window. See the register entry,
correction (7'''), for the full accounting and the alternatives that were checked and rejected.
