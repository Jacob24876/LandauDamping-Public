---
module_path: LandauDamping/Gevrey/EnergyBootstrap/Improvement.lean
import_path: LandauDamping.Gevrey.EnergyBootstrap.Improvement
namespace: LandauDamping.EnergyBootstrap
dependency_layer: Asymptotics
status: partial
source: p09-energy-bootstrap-improvement
alignment:
  - label: eq:P09-Ibounds
    declaration: I_bound_of_boot
    status: partial
    divergence: only the SECOND step of the displayed chain is proved -- from a weighted-density
      bound and the density half of the bootstrap hypothesis to `I <= 4 C_b K_rho eps_0`. The first
      step, the weighted time Cauchy-Schwarz that produces the constant, landed in `AnalysisBase`
      as `OneDimIntegralEstimates.integral_sqrt_one_add_sq_rpow_mul_le` by decision gate G1 and is
      applied at the call site through `jbr_real`.
  - label: cor:P09-improve
    declaration: energy_improvement
    status: partial
    divergence: the source's second bootstrap hypothesis, the energy half, does not appear, because
      in Lean its only role in this corollary -- finiteness of the supremum -- is carried by the
      field `bddE` of `EnergyScalars`. The hypothesis re-appears where the source's own audit says
      it is genuinely used, as the hypothesis `hEner` of `dissipation_bound` and as the ceiling of
      `absorption_of_bootstrap`. The two weighted-density bounds are hypotheses rather than
      instances of the landed time Cauchy-Schwarz.
  - label: cor:P09-diss
    declaration: dissipation_bound
    status: partial
    divergence: the bound is stated at the integral itself rather than at `Diss_eps(T)^2`; the
      identification of the two is a clause of the source's P01-quantities display and is an
      `ENNReal`-to-real bridge that neither repository has (register entry
      `MATH-P09-carrier-seam`). And, like `energy_improvement` beside it and the two theorems it
      chains through, this consumes the whole `EnergyScalars` bundle, so the tex's *derived*
      pointwise forcing bound is a hypothesis field `forcing` here rather than something the Lean
      derives from the P07 corollary and the P08 main theorem.
  - label: prop:P09-singleK
    declaration: singleK_iff
    status: proved
    divergence: clause (i) only -- the equivalence between the improvement implying the single-`K`
      conclusion and the constant inequality. Clause (ii) is `singleK_unobtainable` and clause (iii)
      is `energy_improvement`.
  - label: prop:P09-singleK
    declaration: singleK_unobtainable
    status: partial
    divergence: clause (ii)'s prose -- that the left-hand side is independent of `K` and of
      `eps_0`, hence no choice of `K` large enough and `eps_0` small enough produces the constant
      inequality -- is a statement about how the constants are BUILT, not a proposition. What is
      formalized is its operative contrapositive: if the fixed data already satisfy
      `2 <= 16 N_m C_star C_{b,1}`, the single-`K` conclusion fails for every `K > 0` and every
      `eps_0 > 0`.
tags:
  - landau-damping
  - gevrey
  - energy-bootstrap
  - bootstrap-constants
  - negative-result
  - asymptotics
---

# `cor:P09-improve`, `cor:P09-diss`, and the two `singleK` negative results

## Main definitions
None.

## Main theorems
- `I_bound_of_boot` -- **`eq:P09-Ibounds`**, second step: a weighted density integral bounded by `C_b` times the density quantity is bounded by `4 C_b K_rho eps_0`.
- `energy_improvement` -- **`cor:P09-improve`**: the improvement, with the two bootstrap constants and their asymmetric order.
- `dissipation_bound` -- **`cor:P09-diss`**: the dissipation bound; the one place the energy half of the bootstrap hypothesis is genuinely used.
- `singleK_iff` -- **`prop:P09-singleK`(i)**: the improvement gives the single-`K` conclusion iff a constant inequality holds.
- `singleK_unobtainable` -- **`prop:P09-singleK`(ii)**, in operative form: when the constants are already too large, the single-`K` conclusion fails for every `K` and every `eps_0`.

## Mathematical role
The two constants are not interchangeable and their order is not symmetric: the fixed data fix
`C_star`, `C_sharp`, the two time-weight constants and `N_m`; those fix `K_rho`; `K_rho` fixes
`K_E`; and `K_E` fixes `eps_0`. Reversing the middle two arrows is exactly the defect the negative
results record.

**The single-`K` improvement is not stated in this repository, in any form.** It is false *as a
derivation from P07 and P08*: the background forcing is linear in the solution and of the size of
the density quantity, so it enters the energy additively rather than as (small) times the energy,
and single-`K` closure would need an inequality between constants fixed before `K` and `eps_0` are
chosen. The precedent for declining to state a false verbatim proposition is
`nonlinear_commutator_estimate_absorbed` (P08). Register entry `DEC-P09-twoK` carries the
consequent change to P01's admissibility.

## Downstream users
None yet inside this repository. P01's continuation argument
(`AnalysisBase.Continuation.bootstrap_closure`) is where `energy_improvement` is intended to be
consumed, once P01's admissibility is restated with two constants.

## Compatibility notes
The two weighted-density constants are kept **separate**: they enter in different places -- one
fixes the energy bootstrap constant and the other fixes the smallness of `eps_0` -- so merging them
into a single constant loses information, and the sharp threshold for the underlying time
Cauchy-Schwarz is `b > q + 1/2`, not the first-pass sketch's `b > 6`.

`_hRho` and `_hKE` are kept in the signatures so the hypothesis lists match the blueprint, and are
underscore-prefixed because the proofs do not consume them.

## Deferred tasks
Discharging the two weighted-density hypotheses from the landed time Cauchy-Schwarz, and
identifying the left-hand side of `dissipation_bound` with the square of P01's dissipation
quantity: both are register entry `MATH-P09-carrier-seam`.
