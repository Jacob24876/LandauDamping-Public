---
module_path: LandauDamping/Limit/EpsilonLimit/GlobalSolution.lean
import_path: LandauDamping.Limit.EpsilonLimit.GlobalSolution
namespace: LandauDamping.Limit
dependency_layer: Stability
status: partial
source: cleanld
alignment:
  - label: eq:unreg-profile
    declaration: GlobalEquationFamily.hasDerivAt_globalCoeff
    source: p15-epsilon-limit-scattering
    status: partial
    divergence: >-
      The zeroth velocity moment only, and at every *positive* time rather than including the
      initial time; the evolution at the remaining retained indices is carried at this carrier by
      the norm-closed equation notion `Limit.IsClosedFiniteMomentEquationOn`, not pointwise.
  - label: thm:MV
    declaration: GlobalEquationFamily.globalClassicalSolution_vlasov
    status: partial
    divergence: >-
      Only the PDE clause of the source theorem, at the coefficient-datum boundary: the
      everywhere physical Vlasov equation holds of the global reconstruction at every positive
      time and every point of the torus and velocity space, but uniqueness, the field-damping
      display and the scattering display are not conjoined here.
tags:
  - epsilon-limit
  - r10
  - global-horizon
  - classical-solution
---

# `LandauDamping/Limit/EpsilonLimit/GlobalSolution.lean`

## Main definitions

- `GlobalEquationFamily.globalClassicalSolution` -- the classical reconstruction of the horizon `ceil t + 1`, hence of every horizon that reaches the time.

## Main theorems

- `EpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit_on` -- the landed initial-value identification with the regularized pinning asked on a punctured scale window only.
- `GlobalEquationFamily.hasDerivAt_globalCoeff` -- the pointwise zeroth-moment profile equation at **one** global representative, at every positive time.
- `GlobalEquationFamily.globalClassicalSolution_eq_horizon` -- the global solution restricts to every horizon's reconstruction.
- `GlobalEquationFamily.globalClassicalSolution_eventuallyEq` -- on the interior of a horizon the agreement holds in a whole neighbourhood.
- `GlobalEquationFamily.globalClassicalSolution_zero` -- the initial trace.
- `GlobalEquationFamily.globalClassicalSolution_vlasov` -- the everywhere physical Vlasov equation at **every** positive time, with no horizon binder.
- `GlobalEquationFamily.globalClassicalSolution_eq_of_ae_eq` -- two global carriers over the same equilibrium whose coefficients agree a.e. at every `t >= 0` have the **same classical solution**, at every `t >= 0` and every `(x,v)`.

## Mathematical role

`Limit.EpsilonLimitEquationSetup.classicalSolution` reads exactly the equilibrium's zeroth moment
and the canonical continuous representative `limitCoeffRep t`, both of which are
horizon-independent at a `Limit.GlobalEquationFamily`. So the reconstruction read at the horizon
`ceil t + 1` is one function on the forward half-line restricting to every horizon's own.

This is the horizon half of `MATH-R10-single-horizon`: the landed public existence theorem gives
the equation on a single `Set.Ioo 0 T`, and this gives it at every positive time of one `F`.

## The physical-uniqueness transfer, at the global carrier (R11 audit, 2026-09-11)

`GlobalEquationFamily.globalClassicalSolution_eq_of_ae_eq` is the global analogue of R9's landed
`Limit.EpsilonLimitEquationSetup.classicalSolution_eq_of_ae_eq`, which the fixed-horizon headline
`Limit.thm_MV_public` has conjoined since R9. It adds no analysis: every `t >= 0` is inside
horizon `ceil t + 1` of both families, where the global coefficient *is* that horizon's
`limitCoeffRep` and the global solution *is* that horizon's reconstruction, so the horizon transfer
applies verbatim and the a.e.-to-everywhere upgrade is
`Limit.EpsilonLimitSetup.limitCoeffRep_eq_of_ae_eq`.

It is what makes `thm:MV`'s uniqueness clause a statement about the physical `F` rather than about
an intermediate coefficient representative; `Limit.thm_MV_public_global` conjoins it. The converse
direction -- a classical solution determining its coefficient field -- is still
`MATH-R9-reconstruction-injectivity`, open.

## Compatibility notes

The Vlasov clause transfers because `Set.Ioo 0 T` is an open condition on the time coordinate,
so the global solution and the chosen horizon's reconstruction agree on a whole neighbourhood
and the Frechet derivative is the same continuous linear map.

## Deferred tasks

`MATH-P15E-global-pointwise-representative` asks for a single global pointwise representative
satisfying the zeroth-moment equation at every positive time;
`GlobalEquationFamily.hasDerivAt_globalCoeff` is exactly that, at this carrier. The landed
`Limit.GlobalEpsilonLimitSetup` is untouched and the entry stays open for it.

The field-damping and scattering clauses are not conjoined here; see
`MATH-R10-comparator-carrier-gap` and `DEC-R10-fielddamping-sibling-not-headline`.
