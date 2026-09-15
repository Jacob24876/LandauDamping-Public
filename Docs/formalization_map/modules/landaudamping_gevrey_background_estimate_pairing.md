---
module_path: LandauDamping/Gevrey/Background/Estimate/Pairing.lean
import_path: LandauDamping.Gevrey.Background.Estimate.Pairing
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: eq:P07-step4
    declaration: abs_inner_background_le
    status: proved
    divergence: the Plancherel step is realized as the Fubini unpacking of the inner product of the
      two weighted coefficient fields in the coefficient `L2` space, which is what
      `lem:P07-isometry` makes available with no convention constant.
  - label: eq:P07-step5
    declaration: abs_inner_background_le
    status: proved
    divergence: Cauchy-Schwarz in the coefficient `L2` space, constant one and no side condition,
      as the source states.
  - label: eq:P07-main
    declaration: abs_inner_background_le
    status: partial
    divergence: coefficient-side -- the pairing is the absolutely convergent sum-integral of
      `eq:P07-step4` rather than the inner product on the physical space, which is
      `Estimate/Physical.lean`; and `ass:P07-R` enters as `L2` membership of the weighted
      coefficient field together with measurability of the unweighted one.
  - label: prop:P07-bg-quantified
    declaration: abs_inner_background_le_gevreyNormB
    status: partial
    divergence: coefficient-side, as for `eq:P07-main`, and specialized to an `LDParameters` so the
      two norms are spelled in the repo's bootstrap vocabulary; nothing beyond `ass:P07-params` is
      consumed, the remaining fields of the hierarchy being present but ignored.
  - label: cor:P07-P09
    declaration: sum_abs_inner_background_le
    status: partial
    divergence: coefficient-side, as for `eq:P07-main`; the constant is the same one and comes out
      of the sum because it is a `def` free of the multi-index.
  - label: rem:P07-realpart
    declaration: re_inner_background_le
    status: proved
    divergence: the real-part bound with the same constant, coefficient-side as for `eq:P07-main`.
tags:
  - landau-damping
  - gevrey
  - cauchy-schwarz
  - plancherel
  - energy-estimate
  - bootstrap
  - asymptotics
---

# P07 slice 5, second half -- Steps 4 and 5, and the P09 form

`sec:P07-proof` Steps 4 and 5, assembled into `eq:P07-main`, then `cor:P07-P09` and
`rem:P07-realpart`.

## Main definitions

- `weightedField` -- the weighted coefficient field, whose `L2` membership is `def:P07-mult-domain`'s "the multiplier applied to the function is defined".

## Main theorems

- `weightedCoeffSq_eq_eLpNorm_weightedField_sq`, `sqrt_weightedCoeffSq_toReal_eq`, `aestronglyMeasurable_weightedField` -- the base's crux identity specialized to the Gevrey weight, and the measurability transfer.
- `abs_inner_background_le` -- **`eq:P07-main`** on the coefficient side: Step 4 is the Fubini unpacking of the inner product, Step 5 is Cauchy-Schwarz with constant one, and the forcing factor is Step 3's bound.
- `sum_abs_inner_background_le` -- **`cor:P07-P09`**, the sum over admissible multi-indices under the **same** constant.
- `streamSymbolA_eq_sobolevGevreyWeight` -- `Rho_eps`' streaming symbol **is** the base's mixed weight on the free-transport line.
- `abs_inner_background_le_gevreyNormB` -- **`prop:P07-bg-quantified`** at an `LDParameters`, with the two norms spelled `gevreyNormB` and `streamNormA`. **This is the item that makes P07 composable with the energy quantity for P09.**
- `re_inner_background_le` -- **`rem:P07-realpart`**.

## Mathematical role

The two steps the source calls Plancherel and Cauchy-Schwarz. Neither carries a convention
constant: `lem:P07-isometry`'s claim that "no convention constants survive" is realized by working
in the coefficient `L2` space directly, where the base's Fubini unpacking is an identity, and
Cauchy-Schwarz there is `norm_inner_le_norm`, constant one and no side condition.

## Downstream users

P09, once migrated; `Estimate/Physical.lean` for the physical restatement.

## Compatibility notes

`ass:P07-R` is split into the two facts the proof consumes: `L2` membership of the weighted
coefficient field (which is exactly `def:P07-mult-domain`'s condition) and measurability of the
unweighted one. `rem:P07-no-L1-f` is honoured -- the coefficient field of the solution is never
opened, and in particular the representation of the velocity-weighted transform as a frequency
derivative is never used.

The specialization to `LDParameters` discharges the whole parameter block from the hierarchy:
`sigma_nonneg`, `s_pos`, `s_le_one`, `lam_pos`, `lam_lt_lam1`. The moment order is the natural floor
of the hierarchy's real field, matching `Ener_eps`' own admissible set.

## Deferred tasks

- The physical restatement of `prop:P07-bg-verbatim` -- the same bound with the pairing written on
  the mixed `L2` space -- is `Estimate/Physical.lean`, per the blueprint's gate G4-a. Without it the
  statements here are a coefficient-side surrogate rather than a statement about the physical space.
- No `sorry`/`admit`/`axiom`.
