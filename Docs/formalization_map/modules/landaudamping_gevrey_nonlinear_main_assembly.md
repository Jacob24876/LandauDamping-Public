---
module_path: LandauDamping/Gevrey/Nonlinear/Main/Assembly.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main.Assembly
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-step3err
    declaration: abs_T_le_of_terms
    status: proved
    divergence: Steps 2-4 of `thm:P08-main`'s proof at one multi-index, as **pure real
      arithmetic**: the four bounds of `cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S` enter as
      hypotheses on free reals `A`, `E_1`, `D_1` rather than as the norms they are, so the theorem
      says nothing about what those quantities mean. That is a generalization, not a weakening --
      `thm:P08-main` instantiates them at `||A rho_eps(t)||`, `E(t)` and `D_1(t)`. The scalar `c`
      is likewise free with `0 <= c`; the source's display is `c = 1` and `thm:P08-main` uses
      `c = (2 * Real.pi) ^ d`, the repository-to-source pairing normalization. `0 <= E_1` and
      `0 <= D_1` are absent because both occur only squared (item 37's precedent).
  - label: eq:P08-Csharp
    declaration: sum_abs_T_le_of_perAlpha
    status: proved
    divergence: Step 5 of `thm:P08-main`'s proof -- the sum over the `N_m` multi-indices and the
      conversion of `E(t)^2` and `D_1(t)^2` by `eq:P08-D1` -- with `C_sharp` and `C_flat` **exactly**
      `Nonlinear/Constants.lean`'s, i.e. `N_m^2 Gamma_m^2 (M_1 + P Omega_m)` and
      `N_m^2 Gamma_m^2 M_2`. Same generalization as the `eq:P08-step3err` row: `A` and the scalar
      `c` are free reals and the per-`alpha` bound is a hypothesis, so no measure theory enters.
      This row claims `eq:P08-Csharp` only for the **assembly** of the two constants out of the
      per-`alpha` bound; the definitions themselves are on the `Constants` page.
tags:
  - landau-damping
  - gevrey
  - constants
  - multi-index
  - arithmetic
  - asymptotics
---

# P08 slice 11d -- Steps 2-5 of `thm:P08-main`, as real arithmetic

Two theorems, both pure real arithmetic: no measure theory, no `[0,infinity]`, no `CylinderL2`, no
coefficient identity. Splitting them out is what lets Step 3's comparison against `eq:P08-Omega` --
the one place `thm:P08-main` uses the *definition* of `Omega_m` -- be audited against tex 2162-2175
line by line, with nothing analytic in the way.

## Main theorems

- `sum_Sin_add_sum_Sout_eq` -- the two `beta`-sums of Step 3 merge termwise: `S^in`'s weight `(1 + |alpha|)` plus `S^out`'s `(1 + |alpha-beta|)` is `OmegaConst`'s `(2 + |alpha| + |alpha-beta|)`.
- `abs_T_le_of_terms` -- **item 74.1**, Steps 2-4 per multi-index (`eq:P08-step2C`, `eq:P08-step3err`).
- `sum_abs_T_le_of_perAlpha` -- **item 74.2**, Step 5 (`eq:P08-Csharp`, `eq:P08-D1`).

## Mathematical role

Step 3 spends exactly two inequalities and no more: the source's own `<t> <= <t>^2` on
`lem:P08-V`'s term (`one_le_jbr`, needing no hypothesis on `t` at all), and `le_OmegaConst`, which
is `eq:P08-Omega` at its defining maximum. Everything else is `ring`.

**`N_m` enters Step 5 twice, which is why `C_sharp` carries `N_m^2`.** Once as the cardinality of
`{alpha : |alpha| <= m}` (`Finset.sum_le_card_nsmul`), and once through `eq:P08-D1`'s
Cauchy-Schwarz (`Efun_sq_le`, `Dfun1_sq_le`). So
`C_sharp = N_m^2 Gamma_m^2 (M_1 + P Omega_m)` and `C_flat = N_m^2 Gamma_m^2 M_2`, which is what
`Nonlinear/Constants.lean` defines. **The approved blueprint's sketch for this step reads as if a
single `N_m` were involved**; a reader sizing the constant from it would be short one factor. Both
occurrences are visible in the proof.

## Downstream users

`Gevrey/Nonlinear/Main.lean` (`thm:P08-main`), which instantiates `c = (2 * Real.pi) ^ d`,
`A = streamNormA`, `E_1 = Efun`, `D_1 = Dfun1`, and supplies the four per-`alpha` bounds from
`prop:P08-decomp`, `cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S`.

## Compatibility notes

The `(2 * Real.pi) ^ d` that every §8.5 bound carries on its left travels through this module as an
**opaque nonnegative scalar** `c` rather than being hard-coded. That keeps the arithmetic layer free
of the normalization question, and at `c = 1` both statements are the source's displays verbatim.
It is a strict generalization of the approved blueprint's shape for items 74.1 and 74.2.

## Deferred tasks

None. `MATH-P08-Nmchoose` is untouched: this module uses only that `N_m` is the cardinality of
`multiIndexLeDeg d m`, never the closed form `binom(m+d,d)`.
