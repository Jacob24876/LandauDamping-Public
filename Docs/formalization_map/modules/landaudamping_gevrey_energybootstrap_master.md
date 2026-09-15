---
module_path: LandauDamping/Gevrey/EnergyBootstrap/Master.lean
import_path: LandauDamping.Gevrey.EnergyBootstrap.Master
namespace: LandauDamping.EnergyBootstrap
dependency_layer: Asymptotics
status: partial
source: p09-energy-bootstrap-improvement
alignment:
  - label: ass:P09-M
    declaration: EnergyScalars
    status: partial
    divergence: the measurability-and-finiteness assumption is carried as six `IntegrableOn` fields
      on `Set.Ioc 0 T` rather than as measurability plus two finite integrals; and `D` is a
      **real** function whose divergent branch is excluded by the field `intD`, since a real Lean
      functional would return the junk value `0` where the source's dissipation is `+infinity`.
  - label: ass:P09-E
    declaration: EnergyScalars
    status: partial
    divergence: the integrated energy inequality is a field of the bundle rather than a derived
      statement, exactly as the source hypothesizes it; and it is stated over abstract scalars, so
      the two pairings of the source are collapsed into the single forcing function `G`.
  - label: ass:P09-SR
    declaration: EnergyScalars
    status: partial
    divergence: only the **sign clauses** of the regularity assumption are carried (nonnegativity
      of the five scalars, each stated on `Set.Icc 0 T` exactly as the source states them);
      real-valuedness of the solution and P07's and P08's standing regularity are discharged
      upstream by whoever supplies the fields. More generally the five scalars are
      arbitrary real functions of `t` rather than the PDE functionals, so every hypothesis of the
      source that is not an inequality between them -- (W), (F0), and the parameter list (P) beyond
      the sign clauses -- is discharged by the caller.
  - label: eq:P09-collected
    declaration: EnergyScalars.integrated
    status: proved
  - label: eq:P09-Mineq
    declaration: EnergyScalars.sq_sup_le
    status: proved
  - label: thm:P09-master
    declaration: EnergyScalars.sup_le
    status: partial
    divergence: proved from the `EnergyScalars` bundle, i.e. over abstract real scalars, so
      "the master estimate is proved" must never stand unqualified -- the PDE content sits in
      whoever supplies the `energy` and `forcing` fields, and supplying `forcing` from the landed
      P07 and P08 estimates is blocked on register entries `MATH-P09-carrier-seam` and
      `MATH-P08-main-conditional` (P08's headline is itself conditional on a 134-field
      `Nonlinear.MainData`). The source's finiteness of the energy is carried by the field `bddE`.
      Concretely, the source's own proof of the master estimate *derives* its pointwise forcing
      bound by invoking the P07 corollary and the P08 main theorem inside the proof of
      `prop:P09-pointwise`; the Lean takes that derived bound as the hypothesis field `forcing`
      instead, which is the same narrowing already recorded on the `prop:P09-pointwise`,
      `cor:P09-improve` and `EnergyScalars` rows.
  - label: eq:P09-master-diss
    declaration: EnergyScalars.dissipation_le
    status: partial
    divergence: same narrowing as the `thm:P09-master` row, and for the same reason -- this
      theorem consumes the whole `EnergyScalars` bundle, so the tex's *derived* pointwise forcing
      bound (which its Step 5 reaches through the same `prop:P09-pointwise` route, itself proved
      from the P07 corollary and the P08 main theorem) is a hypothesis field `forcing` here rather
      than something the Lean derives. Additionally the bound is stated at the dissipation integral
      itself rather than at the square of P01's dissipation quantity; identifying the two is an
      `ENNReal`-to-real bridge neither repository has (register entry `MATH-P09-carrier-seam`).
tags:
  - landau-damping
  - gevrey
  - energy-bootstrap
  - abstract-scalars
  - supremum
  - asymptotics
---

# `thm:P09-master` over abstract real scalars

## Main definitions
- `EnergyScalars` -- the hypothesis bundle: four real constants, six real functions of `t`, the sign clauses, the integrability of the measurability assumption, the boundedness `bddE`, the integrated energy inequality, and the absorbed pointwise forcing bound.

## Main theorems
- `setIntegral_weight_mul_le` -- Step 2 isolated: a nonnegative weight against a function bounded by `c` on `(0,t]` integrates to at most `c` times the weight's integral over all of `(0,T]`.
- `EnergyScalars.integrated` -- **`eq:P09-collected`**, Step 1: integrate the energy inequality against the forcing bound and subtract the finite dissipation integral once.
- `EnergyScalars.sq_sup_le` -- **`eq:P09-Mineq`**, Steps 2-3: majorize by the supremum and take it.
- `EnergyScalars.sup_le` -- **`eq:P09-master`**, Step 4: close by `QuadraticClosure.quadratic_closure`.
- `EnergyScalars.dissipation_le` -- **`eq:P09-master-diss`**, Step 5: the dissipation bound, in conclusion position.

## Mathematical role
P09 contains no PDE estimate: it integrates the energy identity, absorbs the dissipation against
P08's second term, and closes an algebraic bootstrap. Stating it over abstract scalars is what the
source's own framing asks for, and it buys three things: the layer is independent of the P01 radius
change (no declaration here names `lam`), the two directions of `lem:P09-QE` become named
hypothesis fields rather than hidden assumptions, and P01's `Ener_eps` is reached by
*instantiation* rather than redefinition.

**`bddE` is doing the work the source assigns to the finiteness of the energy.** The paper's
closure lemma hypothesizes that the supremum is finite and observes that dropping it makes the
inequality vacuous; Lean loses that hypothesis for free at the type `Real`, and gets it back here,
because `sSup` of an unbounded or empty set of reals is the junk value `0`. Without `bddE`
everything in this module would be provable and worthless.

## Downstream users
`Gevrey/EnergyBootstrap/Improvement.lean` (the two bootstrap corollaries and the two negative
results) and `Gevrey/EnergyBootstrap/Instantiation.lean` (the specialization at `Ener_eps`).
`Gevrey/EnergyBootstrap/Absorption.lean` produces the `forcing` field.

## Compatibility notes
The bracket square is `jbr tau ^ (2 : Real)`, i.e. `Real.rpow`, throughout; a `2 : Nat` in that
slot will not rewrite against it. `jbr tau = Real.sqrt (1 + tau^2)` by `jbr_real`, which is the
route by which `OneDimIntegralEstimates.integral_sqrt_one_add_sq_rpow_mul_le`
(`lem:P09-timeweight`, landed in `AnalysisBase` by decision gate G1 of the P09 blueprint) bounds
the two time integrals.

`Nm` here is a **real** parameter with `1 <= Nm`, not `Nonlinear.Nm : Nat`; the cast happens at the
instantiation.

**Every sign clause is stated on `Set.Icc 0 T`, and for `dlnn` that is load-bearing.** The source
states them on the interval, and at the substitution P09 must eventually support --
`dotlam := fun t => -deriv (lam P) t` -- the field is **false for `t < 0`**: the radius derivative
is `-(delta*a*t*<t>^{-a-2})`, positive there, which is exactly why `deriv_lam_nonpos`
(`Gevrey/Radius.lean`) is itself gated on `0 <= t`. A global quantifier would have made this bundle
unbuildable at the real radius without reshaping `dotlam` outside the interval, which nothing in
the source asks for.

## Deferred tasks
Supplying the `energy` and `forcing` fields from the landed P07 and P08 estimates is blocked on
`MATH-P09-carrier-seam`; the time-dependent-multiplier energy identity that would produce the
integrated energy inequality is `MATH-P00B-tdmult`. Both are open register entries, not gaps in
this module.
