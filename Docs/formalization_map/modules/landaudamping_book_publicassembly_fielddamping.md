---
module_path: LandauDamping/Book/PublicAssembly/FieldDamping.lean
import_path: LandauDamping.Book.PublicAssembly.FieldDamping
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_publicVlasovSolution_fieldDamping
    status: partial
    divergence: "Three of `thm:MV`'s four clauses (`cleanLD.tex:105-154`) of ONE `F`, at
      `thm:MV`'s own binders: the initial datum `F(0) = f^0 + h_in`, the physical Vlasov equation
      at every point of `(0,T) x T^d x R^d`, and the Landau-damping display
      `sum_{k/=0} e^{2 lam2 <k,tk>^s} ||E_F(t,k)_j||^2 <= K_F eps_0^2` for that same `F`'s own
      field. Narrower than the source on six recorded counts: a single horizon `T` rather than
      every `T > 0`; the narrowed exponent range `s in (1/3,1)` and the strengthened moment order
      `m > d+4` of locked decisions 11 and 13; the field display for ALMOST EVERY `t in (0,T]`
      where the source states every `t`, the null set being the constructed solution's Volterra
      identity;
      and the fourth clause -- the scattering rate -- is absent, since
      `Limit.ScatteringData` is still unconstructed at the limit family
      (`MATH-R6-scatteringdata-unconstructed`). Since 2026-09-11 the theorem carries NO item
      beyond those of `Limit.exists_publicVlasovSolution`: the last one,
      `Limit.InitialClass` at the datum, is discharged by
      `Limit.initialClassAt_datumRadius_of_classes` (R11 Part A), and the other two were
      discharged on 2026-09-10."
tags:
  - public-assembly
  - landau-damping
  - field
  - carrier-unification
  - r10
---

# Three of `thm:MV`'s clauses at one `F`, at `thm:MV`'s own binders

## Main definitions

- `publicEps1` — the corrected sufficient threshold read at R1's public equilibrium.

## Main theorems

- `exists_publicVlasovSolution_fieldDamping` — existence, the initial trace, the everywhere
  physical Vlasov equation and `thm:MV`'s Landau-damping display, all of one
  `EpsilonLimitEquationSetup`'s classical solution, at `thm:MV`'s own binders.

## R11 Part A -- the datum class is now discharged, not carried (2026-09-11)

The `IC : Limit.InitialClass P f_in` binder that stood on this theorem is **gone**. R11 Part A
generalized the datum class over its Gevrey radius (`Limit.InitialClassAt`) and proved
`Limit.initialClass_of_momentGev`, which builds it from the `MomentData`/`GevData` this theorem
already carries at any radius strictly below `lambda_1`; the instance used is
`Limit.initialClassAt_datumRadius_of_classes MD GD` at `lam' = Limit.datumRadius P`. The theorem's
binder list is now **binder for binder** `Limit.exists_publicVlasovSolution`'s, so the field clause
costs the public headline nothing, and `DEC-R10-fielddamping-sibling-not-headline` is closed.

## Mathematical role

`Book/PublicAssembly/Existence.lean` proves the existence and initial-datum clauses at the public
binders; `Book/PublicAssembly/Clauses.lean` proves the field display, but at the
eps-REGULARIZED solution at a fixed `eps > 0`, which is a different object. That split is
`_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap` carrier (b), and
`Limit/EpsilonLimit/UniformField/` closes it. This module reads the closure at R1's public
parameters.

The bounded object is the equation's own field: the display is written at
`Limit.bareFieldCoeff W (D.limitCoeffRep t)`, and the Vlasov clause's field is
`Limit.physicalField W (D.limitCoeffRep t) t x j`, which is by definition
`sum_k bareFieldCoeff W (D.limitCoeffRep t) t k j * latticeChar k x`.

## Why this is a sibling of `Limit.thm_MV_public` and not a replacement

It carries three items that theorem does not — `Limit.InitialClass`, the all-order equilibrium
fibre measurability, and the two scale-dependent licences of `DEC-P23-headline-licences`.
Folding them into `Limit.thm_MV_public` would strengthen that theorem's
hypothesis list, which is a decision for the headline's owner and not a formalization step. And in
any case `thm:MV`'s fourth clause is carrier (c), still open: `Limit.ScatteringData` is
unconstructed at the limit family, so no theorem in this tree can yet conjoin all four.

## Downstream users

None yet. `Book/PublicAssembly.lean`'s clause table names it.

## Deferred tasks

The legacy `SmallData` premise is preserved. Internally it is transported at no cost to
`SmallDataAt P (datumRadius P)` by radius monotonicity before applying the migrated field supplier.

- **The residual is carrier (c)** of `_formalization/deferrals.yaml#MATH-R10-comparator-carrier-gap`
  — `thm:MV`'s scattering clause, at a bundle no declaration inhabits.
- **Whether to fold this clause into `Limit.thm_MV_public`** is
  `_formalization/deferrals.yaml#DEC-R10-fielddamping-sibling-not-headline`.
- **`K_F` and `eps_*` are bound after the datum**, where `thm:MV` binds them before it;
  `Limit.thm_MV_public_global` has the source's order, this fixed-horizon chain does not.
  Register entry `DEC-R11-fieldclause-constant-order`, filed 2026-09-11.
- **Threshold positivity and its internal caller application await elaboration** —
  `_formalization/deferrals.yaml#MATH-R10-fielddamping-eps1-nonvacuity`.
- **No `#print axioms` line in `Meta/AxiomsAudit/`**, on exactly the precedent
  `landaudamping_book_publicassembly.md` records for `Limit.thm_MV_public`: the audit tracks the
  `main_`-aliased public surface, and this theorem deliberately has no alias while the clause
  table still has two carriers in it. The line goes in together with the alias.

## R11 note (2026-09-11)

`Limit.exists_publicVlasovSolution_fieldDamping` lost two antecedents: `Limit.RegEnergyInput` and
the `regProfileRhs` interval-integrability licence are theorems of the returned family's own
window-uniform Gevrey envelope, which
`Limit.exists_uniform_fieldCoeff_bound_of_classes` now exports. The antecedent list inside the
existential is therefore `Limit.exists_publicGlobalVlasovSolution`'s, which is what let the field
clause be folded into `Limit.thm_MV_public_global` with no antecedent growth. This theorem is
retained as the fixed-horizon reading; the global one supersedes it.
