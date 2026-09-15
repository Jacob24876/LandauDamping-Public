---
module_path: LandauDamping/Gevrey/Nonlinear/Main/Functionals.lean
import_path: LandauDamping.Gevrey.Nonlinear.Main.Functionals
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: production
source: p08-energy-nonlinear-commutator
alignment:
  - label: eq:P08-Efunctional
    declaration: Efun
    status: proved
    divergence: `E(t) = sum_{|beta| <= m} ||B v^beta f_eps(t)||` at the *specific* family the
      source names, rather than at `sumMixedL2`'s abstract one -- this is the instantiation that
      `Gevrey/Nonlinear/VelocityWeight.lean`'s row records as supplied by the consumer. The family
      is written on the coefficient side, `beta |-> B . widehat{v^beta f}` through `fiberCoeff`,
      and is tied to a cylinder realization `w_beta` of `v^beta f` only through the naming equation
      of `weightMul_srcCoeffIntegral_eq_energyFamily`; `f` itself is a free `CylinderL2 d d` and is
      not `f_eps(t)`.
      **Why this row is `proved` while `eq:P08-Dfunctional` below is `partial`, since the two share
      a divergence paragraph and the asymmetry looks like an oversight:** both carry the
      instantiation narrowing (a free `f`), and that one is a *generalization* -- the definition is
      stated at more profiles than the source's, which is the safe direction and is not what
      `partial` is for. `Dfun` carries an **additional** narrowing that `Efun` does not: the source's
      `D(t)` is `[0,infinity]`-valued and `rem:P08-R-is-rhs` lets `thm:P08-main` hold vacuously at
      `D(t) = +infinity`, whereas the Lean `Dfun` is real and returns a junk `0` on the divergent
      branch. That is a claim *narrower* than its label, hence `partial`. Do not "reconcile" the two
      rows by moving this one to `partial`; the difference is the classification working.
  - label: eq:P08-Dfunctional
    declaration: Dfun
    status: partial
    divergence: `eq:P08-Dfunctional` is `[0,infty]`-valued and `rem:P08-R-is-rhs` allows
      `thm:P08-main` to hold vacuously with `D(t) = +infty`; the Lean `D(t)` is the **real**
      functional `sumMixedL2Sq`, which returns `0` on a divergent branch. Finiteness is therefore
      hypothesised (by `Nonlinear.MainData`) and re-exported in conclusion position by
      `thm:P08-main`, so the Lean statement is silent exactly where the source is vacuous rather
      than converting a vacuous truth into a claim about a junk zero. Same instantiation narrowing
      as `Efun`: the profile `f` is a free `CylinderL2 d d`.
  - label: eq:P08-D1
    declaration: Dfun1_sq_le
    status: proved
    divergence: `D_1(t)^2 <= N_m D(t)` at the source's own family, i.e.
      `VelocityWeight.sumMixedL2_sq_le` instantiated at `dissipFamily`. `Efun_sq_le` is the *same*
      inequality at `energyFamily`, which is Step 5 of `thm:P08-main`'s proof; the source states
      the two separately and they are one Cauchy-Schwarz.
  - label: eq:P08-Omega
    declaration: le_OmegaConst
    status: proved
    divergence: the *defining maximum* of `eq:P08-Omega`, in the direction Step 3 of
      `thm:P08-main`'s proof consumes: for `|alpha| <= m` the bracket
      `|alpha| + sum_{0 /= beta <= alpha} C(alpha,beta) Sigma^{(|beta|)} (2 + |alpha| + |alpha-beta|)`
      is at most `Omega_m`. This is the only place `thm:P08-main` uses the *definition* of `Omega_m`
      rather than its value. `(sum_j (alpha j - beta j) : R)` is real subtraction of casts, matching
      `OmegaConst`'s own spelling, not truncated natural subtraction.
tags:
  - landau-damping
  - gevrey
  - energy-functional
  - velocity-moment
  - multi-index
  - asymptotics
---

# P08 slice 11a -- the functionals of `thm:P08-main`, and the bridges §8.5 needs

The definitions layer of `sec:P08-main`. Four functionals, two families, and the four small facts
that make `cor:P08-maincomm` (item 66) and `lem:P08-vSeps-norm` (item 37) speak about the same
real number.

## Four symbols, one pair of functionals

`sumMixedL2` and `sumMixedL2Sq` (`Gevrey/Nonlinear/VelocityWeight.lean`) are the linear and
squared sums over `{beta : |beta| <= m}`. The source's four symbols are those two functionals at
the two families defined here:

| source | here | family |
|---|---|---|
| `E(t)` (`eq:P08-Efunctional`) | `Efun` | `energyFamily` |
| `sum_{|beta| <= m} ||F_beta||^2` (Step 5's first factor) | `Fsq` | `energyFamily` |
| `D_1(t)` (`eq:P08-D1`'s left side) | `Dfun1` | `dissipFamily` |
| `D(t)` (`eq:P08-Dfunctional`) | `Dfun` | `dissipFamily` |

So `Efun_sq_le` and `Dfun1_sq_le` are **one** Cauchy-Schwarz at two families. The Cauchy-Schwarz
itself is not restated here; it is `sumMixedL2_sq_le`, and this module only instantiates it.

## Main definitions

- `energyFamily` -- `beta |-> B . widehat{v^beta f}`, the family `eq:P08-Efunctional` sums over,
  written through item 37's `M`-slot at `M = 1`.
- `dissipFamily` -- the same at `M = <k,eta>^{s/2}`, the family `eq:P08-Dfunctional` sums over.
- `Efun` -- **`eq:P08-Efunctional`'s `E(t)`**.
- `Dfun1` -- **`eq:P08-D1`'s `D_1(t)`**.
- `Dfun` -- **`eq:P08-Dfunctional`'s `D(t)`**, the second term of `eq:P08-main`'s right side.
- `Fsq` -- `sum_{|beta| <= m} ||F_beta||^2`, the first term's variable factor.

## Main theorems

- `Efun_nonneg`, `Dfun1_nonneg`, `Dfun_nonneg`, `Fsq_nonneg` -- the four positivity lemmas; `Dfun_nonneg` is what `cor:P08-verbatim` spends.
- `sobolevGevreyWeight_half_split` -- `B(sigma+1+s/2) = <k,eta>^{s/2} B(sigma+1)`, the identity that puts item 66's dissipation weight in item 37's `M`-slot. Every `d`, every `(sigma, lam, s)`, every `(k, eta)`.
- `weightMul_srcCoeffIntegral_eq_energyFamily`, `weightMul_srcCoeffIntegral_eq_dissipFamily` -- item 66's carrier **is** item 37's carrier, given the naming equation for `w_beta`. Every `d`, `beta`, `(sigma, lam, s)`; no integrability, no measurability.
- `memLp_summable_and_mixedL2_weightMul_le_GammaConst_Efun`, `memLp_summable_and_mixedL2_weightMul_le_GammaConst_Dfun1` -- **`lem:P08-vSeps-norm` (item 37) at the carrier `cor:P08-maincomm` uses**: for `|gamma| <= m` and `w_gamma` naming `v^gamma g`, the two finiteness clauses plus `||B . w_gamma-hat|| <= Gamma_m E(t)` resp. `<= Gamma_m D_1(t)`. Items 72 and 73 spend item 37 through these, once per multi-index, instead of re-deriving the composition at every summand.
- `memLp_summable_and_mixedL2_weightMul_le_Efun` -- the **unregularized** slot, and the reason it is
  a separate declaration. `lem:P08-V` pairs two `S_eps`-images, so both factors go through item 37
  and pick up `Gamma_m`; each half of `lem:P08-S` pairs one `S_eps`-image against `B u_gamma` with
  `u_gamma = v^gamma f_eps(t)` and **no** `S_eps`, and for that slot `B u_gamma-hat` *is* the
  `gamma`-member of the `E`-family, so the bound is `E(t)` on the nose by `Finset.single_le_sum` --
  no velocity-moment expansion, no `Gamma_m`, no `eps` and no `def:P08-Seps`. Consumed by
  `Main/Mismatch/Summands.lean`.
- `norm_fieldSymbol_coord_le` -- `|E-hat_j(l)| <= |E-hat(l)|`, the step inside `lem:P08-V`'s proof that lets `lem:P08-T0` (stated at the whole vector) be applied to one component.
- `mixedL2_energyFamily_le_Efun`, `mixedL2_dissipFamily_le_Dfun1` -- one member of a family is at most the sum, for `|beta| <= m`.
- `Efun_sq_le`, `Dfun1_sq_le` -- Step 5 of `thm:P08-main` and `eq:P08-D1`, the same inequality at the two families.
- `le_OmegaConst` -- `eq:P08-Omega` at its defining maximum, for `|alpha| <= m`.

## Mathematical role

Nothing here is an estimate in the analytic sense: every statement is an identity, a positivity, or
a `Finset` comparison, and all are valid at **every** `d`, `m`, and every real `sigma`, `lam`, `s`.
No parameter bundle, no smallness, no `LDParameters`.

The load-bearing pair is `weightMul_srcCoeffIntegral_eq_energyFamily` and its twin. Item 66 bounds
`mixedL2 (weightMul B (srcCoeffIntegral d d w_beta))`; item 37 bounds
`mixedL2 (weightedVelocityField (M . B) beta (fiberCoeff f))`. Without an identity between the two,
`thm:P08-main` does not typecheck, and the failure appears only at the last assembly step. The
identity rests on `srcCoeffIntegral_velocityMul`
(`Gevrey/Nonlinear/Decomposition/Extensionality.lean`), which commutes `v^beta` past `fiberCoeff`
from the naming equation alone.

**That commutation is the seam `Gevrey/Nonlinear/VelocityWeight.lean`'s docstring used to record as
missing.** It is not missing; it is supplied by slice 10, and this module is where it is spent.
The stale sentence -- which read "a consumer wanting one must prove that commutation first", i.e.
it *instructed* a reader to redo landed work -- was corrected in that file at the slice-11 audit
(2026-08-08). Both halves are kept on the record because the failure mode is the packet's most
persistent one: a true statement that stops being true when a later slice lands, sitting in a
prose channel no gate reads.

## Downstream users

`Gevrey/Nonlinear/Main/Moment.lean` (`lem:P08-V`), `Gevrey/Nonlinear/Main/Mismatch/`
(`lem:P08-S`), `Gevrey/Nonlinear/Main/Assembly.lean` (Steps 2-5, via `le_OmegaConst` and the two
Cauchy-Schwarz instances) and `Gevrey/Nonlinear/Main.lean` (`thm:P08-main`, `cor:P08-verbatim`).

## Compatibility notes

`energyFamily`'s weight is spelled `fun k eta => (1 : R) * sobolevGevreyWeight (sigma+1) lam s k eta`
with the `1 *` present. That is not cosmetic: item 37 is stated at
`fun k eta => M k eta * sobolevGevreyWeight (sigma+1) lam s k eta`, so the family in this shape is
usable by `exact` at `M = fun _ _ => 1`. The `one_mul` is discharged once, inside
`weightMul_srcCoeffIntegral_eq_energyFamily`.

## Deferred tasks

None owed by this module. The `[0,infty]` reading of `eq:P08-Dfunctional` is declined here by the
decision recorded on `Dfun`'s row and in `MATH-P08-sumMixedL2Sq-real`; the alternative (gate
G74-D-B of `_formalization/p08_slice11_main.blueprint.md`) was priced and not taken.
