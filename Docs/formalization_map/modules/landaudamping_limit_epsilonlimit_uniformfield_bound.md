---
module_path: LandauDamping/Limit/EpsilonLimit/UniformField/Bound.lean
import_path: LandauDamping.Limit.EpsilonLimit.UniformField.Bound
namespace: LandauDamping.Limit
dependency_layer: Asymptotics
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_uniform_fieldCoeff_bound_of_classes
    status: partial
    divergence: "`thm:MV`'s Landau-damping display for the electric field
      (`cleanLD.tex:146-148`) at the REGULARIZED fields `FieldTrace.fieldCoeff eps W ((S eps).a t
      0)` of one scale family, at the source's own radius `lam2` and exponent `s`, with `K_F` and
      the threshold `eps_*` bound BEFORE the scale AND (since 2026-09-11) before the initial datum,
      which is quantified inside the conclusion -- the source's own order, and `AGENTS.md`'s
      constants-uniform-by-type rule. Narrower than the source in that it is still a
      statement at positive `eps` (the passage to the limit is
      `Limit.exists_epsilonLimitSetup_fieldDamping_of_classes`); in that it inherits every
      disclosure of `Limit.exists_regProfileFamily_globalData_of_classes` and
      `Limit.exists_fieldPtSq_bound_of_globalData`, in particular the three analytic licences of
      `DEC-P23-headline-licences` and the four admissible classes, none discharged here; and in
      that the conclusion holds for ALMOST EVERY `t in (0,T]` where the source states every `t`,
      the null set being the constructed solution's Volterra identity `GlobalData13.hvolt`."
tags:
  - field
  - epsilon-limit
  - epsilon-uniform
  - landau-damping
  - r10
---

# The eps-uniform field bound at the eps-limit layer's own scale family

## Main theorems

- `norm_fieldCoeff_eq` — `||E_eps(t,k)_j|| = |k_j| |W(k)| |rho-hat_eps(t,k)|`, from
  `FieldTrace.fieldCoeff`'s definition and `||-i|| = 1`.
- `exists_uniform_fieldCoeff_bound_of_classes` — one `K_F` and one `eps_*`, chosen before the
  scale and before the datum, and then at every admissible datum over this equilibrium a family
  `S` with `sum_{k/=0} e^{2 lam2 <k,tk>^s} ||E_eps(t,k)_j||^2 <= K_F eps_0^2` at every window
  scale, a.e. `t` in `(0,T]` and every component `j`.

## Mathematical role

`Limit.ptwise_density_and_field_bound_uniform_of_classes` proves the field display with a constant
chosen before the scale, but at a solution it exhibits itself;
`Limit.exists_regProfileFamily_globalData_of_classes` produces one family that both carries the
bundle at every window scale AND is admissible as the `S` field of a `Limit.EpsilonLimitSetup`.
Composing them gives the statement the `eps -> 0` passage consumes.

## From a "field-mode modulus" to the field itself

`Limit.exists_fieldPtSq_bound_of_globalData` bounds any nonnegative `E` dominated by
`|k| |W(k)| |rho-hat(t,k)|`. The regularized field coefficient is
`E_eps(t,k)_j = -i k_j W(k) rho-hat_eps(t,k)`, so
`||E_eps(t,k)_j|| = |k_j| |W(k)| |rho-hat_eps(t,k)| <= |k| |W(k)| |rho-hat_eps(t,k)|` by
`CylinderFourier.abs_intCast_le_latticeNorm`. That single inequality is the whole of the
specialization; the bundle's own pinnings (`G.data13.W = W`, `G.data13.rho` the family's regularized
density trace) are what make `rho-hat` in the estimate and `rho-hat` in the field the same function.

## Why the constants sit outside the datum quantifier (R11 audit, 2026-09-11)

`thm:MV` chooses `eps_*` and `C` from the fixed parameters and the displayed analytic bounds for
`f^0`, i.e. before `h_in`, and `AGENTS.md`'s non-negotiable *constants uniform-by-type* rule says
the same syntactically. The earlier shape of this theorem bound `K_F` and `eps_*` after the datum
binder `f_in`, which left open -- as a matter of what the statement says, not of what the proof
does -- that they might grow with the datum, and a datum-dependent `K_F` makes the field display
vacuous per datum. They never did: `eps_*` is `Limit.epsStarAt` at the equilibrium's own constants
and `K_F` is `Limit.exists_fieldPtSq_bound_of_globalData`'s, and neither call reads `f_in`. The
restructuring was a binder reordering with no new mathematics; `Limit.thm_MV_public_global`
consumes the new shape.

## Downstream users

`Limit.exists_epsilonLimitSetup_fieldDamping_of_classes` (`UniformField/Display.lean`),
`Limit.thm_MV_public_global` (`Book/PublicAssembly/GlobalFourClause.lean`).

## Deferred tasks

- The fixed-horizon consumers (`Limit.exists_epsilonLimitSetup_fieldDamping_of_classes`,
  `Limit.public_field_damping`, `Limit.thm_MV_public`) re-bind `K_F`/`eps_*` inside their own
  conclusions, after their datum binders. Register entry
  `DEC-R11-fieldclause-constant-order`, filed 2026-09-11.
