---
module_path: LandauDamping/Limit/GlobalData/PtwiseSplit.lean
import_path: LandauDamping.Limit.GlobalData.PtwiseSplit
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: production
tags:
  - density
  - pointwise-estimate
  - gevrey
  - r6r7
---

# The fixed-time density mass and its five-term split (BMM `lem:Ptwise`, item 1)

## Main definitions

- `rhoPtSq` — `norm(A rho-hat(t))^2` in `ell^2_k` at a fixed time, in this repository's
  `<t>^{2b}`-weighted symbol.

## Main theorems

- `rhoPtSq_eq_rhoIntegrand` — the quantity is `LandauDamping.Rho_eps`'s own integrand read at a
  fixed time; unconditional.
- `rhoPtSq_le_five` — the five-term Cauchy-Schwarz split: a decomposition of `rho-hat(t)` into
  five pieces at every nonzero mode costs a factor `5`.

## Mathematical role

Layer 1 of the R11 split of `Limit/GlobalData/PtwiseDensity.lean` (which had reached 836 lines,
over this repository's 800-line hard cap). It carries the *quantity* of BMM's `lem:Ptwise` and
nothing else: no estimate in `t` appears here, and no hypothesis beyond the decomposition itself.

`rhoPtSq_eq_rhoIntegrand` is what makes the whole Stage-A argument a statement about a landed
object rather than a new one: the conclusion of `Limit.ptwise_density_bound` is literally a bound
on the time slice of `LandauDamping.Rho_eps`'s integrand, **including** its `<t>^{2b}` weight,
which BMM's `A` does not carry. On that axis the Lean statement is stronger than the source's
`ctrl:MidPt`, not weaker.

`rhoPtSq_le_five` pins the source's `<~` to the explicit Cauchy-Schwarz constant
`(sum_{i<=5} x_i)^2 <= 5 sum x_i^2`, and takes the decomposition as a hypothesis rather than
deriving it: at the constructed solution it is supplied by `Limit.hvolt_of_solution`
(`eq:P11-D-exact-flat`) composed with `Volterra.Resolvent.volterra_solve` (`prop:P10-volterra`).

## Source correspondence

BMM, *Landau damping: paraproducts and Gevrey regularity*, arXiv:1311.2870, `lem:Ptwise`
(`:1802-1807`); the split is `ineq:RhoPtwiseBd` (`:1813`). The full source table, and the reason
it is recorded as prose rather than as an `alignment:` block
(`_formalization/deferrals.yaml#DEC-R6R7-bmm-source-registration`), live on
`landaudamping_limit_globaldata_ptwisedensity.md`.

## Downstream users

Everything in the Stage-A cluster: `Limit/GlobalData/PtwiseInitial.lean`,
`PtwiseBackground.lean`, `PtwiseReaction.lean`, `PtwiseTransport.lean`, `PtwiseDefect.lean` and
the assembly `PtwiseDensity.lean`, plus Stage B's `PtwiseField.lean`.

## Compatibility notes

Pure relocation from `PtwiseDensity.lean` at R11: no declaration renamed, no statement changed,
no proof step altered. `LandauDamping/All.lean` imports this module explicitly, and every former
importer of `PtwiseDensity` still sees these three declarations through that module's imports.
