---
module_path: LandauDamping/Limit/EpsilonLimit/UniformField/Display.lean
import_path: LandauDamping.Limit.EpsilonLimit.UniformField.Display
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_epsilonLimitSetup_fieldDamping_of_classes
    status: partial
    divergence: "`thm:MV`'s Landau-damping display for the electric field
      (`cleanLD.tex:146-148`) at the `eps -> 0` LIMIT field
      `bareFieldCoeff W (D.limitCoeffRep t)` of an `EpsilonLimitEquationSetup` built at the same
      scale family the regularized bound holds at, at the source's own radius `lam2` and exponent
      `s`, with `K_F` and `eps_*` bound before the scale. This is carrier (b) of
      `MATH-R10-comparator-carrier-gap` closed. Narrower than the source in three recorded ways:
      the conclusion holds for ALMOST EVERY `t in (0,T]` where the source states every `t`, the
      null set being the constructed solution's Volterra identity `GlobalData13.hvolt`; the three
      analytic licences of `DEC-P23-headline-licences` are carried and discharged nowhere; the
      `RegClassResidual` and `RegEnergyInput` of `MATH-R8-epsilonlimitsetup-uniform-regclass` and
      `MATH-P15D-regclass-globaldata` and the `regProfileRhs` interval-integrability licence are
      carried at the returned family. Threshold positivity is derived from the equilibrium;
      this hypothesis-removal implementation awaits elaboration."
tags:
  - field
  - epsilon-limit
  - epsilon-uniform
  - landau-damping
  - r10
  - carrier-unification
---

# `thm:MV`'s field display at the `eps -> 0` limit's own field

## Main theorems

- `eps1_le_one` — `eps_1 <= 1`, since `Density.eps1` is a `min` with `1`.
- `tendsto_windowSeq` — the window sequence `eps_n = eps_1/(n+1)` tends to `0` from the right.
- `windowSeq_le` — and lies in `(0, eps_1]`.
- `exists_epsilonLimitSetup_fieldDamping_of_classes` — an `EpsilonLimitEquationSetup` at the family
  of `Limit.exists_uniform_fieldCoeff_bound_of_classes`, with `thm:MV`'s field display at its own
  limiting field.

## Mathematical role

The three pieces are in place before this module: `Limit.exists_uniform_fieldCoeff_bound_of_classes`
(a family, a constant and a threshold all fixed BEFORE the scale, with the display at every
regularized member in the window), `Limit.epsilonLimitSetupOf` (that same family as the scale family
of a `Limit.EpsilonLimitSetup`), and
`Limit.EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform` (the Fatou passage). This module
composes them, and packages the setup as an `EpsilonLimitEquationSetup` — the structure
`Limit.thm_MV_public` produces its classical solution from — by supplying the equilibrium field
from `EC` and the `regProfileRhs` interval-integrability licence as a carried hypothesis.

The display is written at `Limit.bareFieldCoeff W (D.limitCoeffRep t)`, which is exactly the `k`-th
Fourier coefficient of `Limit.physicalField W (D.limitCoeffRep t) t` — the electric field the
everywhere Vlasov equation of `Limit.thm_MV_public` is written with. So this is `thm:MV`'s field
display at that theorem's own kind of `F`, not at a differently-named object.

## Why a sequence, and where the null set goes

The regularized bound holds for almost every `t in (0,T]`, and that null set moves with `eps`. Only
countably many null sets union to a null set, so the passage is taken along `eps_n = eps_1/(n+1)`,
which lies in the window and tends to `0` from the right;
`Limit.EpsilonLimitSetup.gevreyFieldDamping_bare_of_uniform` is stated along an arbitrary such
approach for exactly this reason, and `MeasureTheory.ae_all_iff` does the union.

## The nonempty regularization window

`EquilibriumClass.density_eps1_pos` supplies the positive corrected threshold, including zero
defect. Its internal application replaces the carried `heps1pos` argument. Elaboration of this
caller change remains pending under the user's instruction to defer Lean checks.

## Downstream users

`Limit.exists_publicVlasovSolution_fieldDamping` (`Book/PublicAssembly/FieldDamping.lean`).

## Deferred tasks

- `MATH-R10-comparator-carrier-gap` stays open on carrier (c) alone.
- This theorem re-binds `K_F` and `eps_*` inside its own conclusion, after the datum binders,
  although its producer `Limit.exists_uniform_fieldCoeff_bound_of_classes` now binds them before
  the datum. Register entry `DEC-R11-fieldclause-constant-order`, filed 2026-09-11.
- **The threshold proof and caller cleanup await coordinated validation** —
  `_formalization/deferrals.yaml#MATH-R10-fielddamping-eps1-nonvacuity`.
- **`HYG-all-lean-hard-cap`** — this landing adds four modules to `LandauDamping/All.lean`, which
  was already over `check_file_sizes.py`'s hard cap before it.

## R11 note (2026-09-11)

`Limit.exists_epsilonLimitSetup_fieldDamping_of_classes` now asks **one** antecedent, the
`eps`-uniform `Limit.RegClassResidual`. `Limit.RegEnergyInput` and the `regProfileRhs` interval
integrability are derived from the returned family's own window-uniform Gevrey envelope
(`Limit.regEnergyInput_of_gevWindowRhs`, `Limit.regProfileRhs_intervalIntegrable_of_solution`) --
they were asked only because that envelope was not exported along this route, and
`Limit.exists_uniform_fieldCoeff_bound_of_classes` now exports it. It also exports the
`eps`-uniform `Rho_eps`/`Ener_eps` budgets that R11 Part B's density and energy fields consume.
