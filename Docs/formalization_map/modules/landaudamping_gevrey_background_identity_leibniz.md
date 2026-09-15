---
module_path: LandauDamping/Gevrey/Background/Identity/Leibniz.lean
import_path: LandauDamping.Gevrey.Background.Identity.Leibniz
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: eq:P07-leibniz
    declaration: leibniz_srcFourier
    status: partial
    divergence: the display on the ell-2 frequency space, in the word spelling
      `iteratedFDeriv` uses, and therefore in the form that discharges `lem:P07-identity`'s
      `hLeibniz`; proved under `ContDiff R inf` of the equilibrium's transform where
      `ass:P07-f0`(F0a) supplies only `C^m`. The strengthening is forced by Clairaut alone -- the
      change of norm holds at every order -- and register entry `MATH-P07-normseam` carries the
      finite-order chain that would remove it.
  - label: lem:P07-identity
    declaration: coeff_background_forcing_deriv
    status: partial
    divergence: ONE weakening remains and the list is exhaustive -- the lemma's **first**
      conclusion, that the velocity-weighted forcing lies in the intersection of the integrable and
      square-integrable classes, is still assumed via `H`/`hH` (the square-integrable class) and
      `hwint` (the integrable side), which is the source's Step 1 and needs joint measurability of
      the field synthesis. `eq:P07-leibniz` is no longer assumed: `Phi_alpha` is
      `phiOf (coordDerivFamily (srcFourier f0)) alpha`, the genuine multi-index derivative family,
      and the identification is proved. In exchange the statement carries `ContDiff R inf` of the
      transform where the source gives `C^m`.
  - label: eq:P07-identity
    declaration: coeff_background_forcing_deriv
    status: partial
    divergence: the display itself, pointwise in every lattice point and velocity frequency, with
      the source's bilinear coordinate contraction; same two caveats as the previous row -- Step 1
      assumed, and `ContDiff R inf` in place of `C^m`.
  - label: eq:P07-identity-mod
    declaration: norm_coeff_background_forcing_le_deriv
    status: partial
    divergence: pointwise, with the genuine derivative family, under `ContDiff R inf` in place of
      the source's `C^m`; the modulus bound itself is derived from the equality by the discrete
      Cauchy-Schwarz inequality exactly as the source's proof does.
  - label: eq:P07-identity-mod
    declaration: coeff_background_forcing_le_deriv
    status: partial
    divergence: the same bound in the shape slice 5 consumes, an a.e. statement on the coefficient
      measure with the field written as the field symbol of `eq:P07-field` and with the genuine
      derivative family; the a.e. form is free because the underlying bound is pointwise. Same
      `ContDiff R inf` caveat.
tags:
  - landau-damping
  - gevrey
  - leibniz
  - fourier-identity
  - clairaut
  - derivative-family
  - asymptotics
---

# `eq:P07-leibniz` on the frequency space: discharging `hLeibniz`

`Gevrey/Background/Identity.lean` proved `lem:P07-identity` with one hypothesis it could not
discharge -- `hLeibniz`, the assertion that `phiOf g alpha` **is** `d^alpha_xi (i xi f-hat-0)`. This
module discharges it, so `Phi_alpha` is **certified** to be that derivative rather than a formula
of the right shape.

## Main definitions

- `coordDerivFamily` -- the multi-index derivative family `beta |-> d^beta_xi F` of a function on the frequency space, read through the change of norm. **This is the `g` that `phiOf` was always meant to be fed.**

## Main theorems

- `coordDerivFamily_apply`, `contDiff_euclid_coord`, `contDiff_euclid_coord_smul` -- unfolding and the smoothness of the coordinate-weighted field.
- `continuous_coordDerivFamily`, `aestronglyMeasurable_coordDerivFamily` -- the family is continuous, hence measurable in exactly the shape `thetaAlphaSq_le` asks of the family it is fed.
- `leibniz_srcFourier` -- **`eq:P07-leibniz` on the ell-2 frequency space**, in the word spelling. **This is exactly `hLeibniz`, at `g := coordDerivFamily F`.**
- `srcFourier_velocityWeightedGrad_deriv` -- Step 3 of `lem:P07-identity` with the identity proved.
- `coeff_background_forcing_deriv` -- **`lem:P07-identity` / `eq:P07-identity`** with `hLeibniz` **removed** from the hypothesis list.
- `coeff_background_forcing_zero_deriv`, `norm_coeff_background_forcing_le_deriv` -- the vanishing zero mode and the pointwise modulus form, likewise.
- `coeff_background_forcing_le_deriv` -- **the chain closer**: `eq:P07-identity-mod` in the exact shape of `weightedCoeffSq_background_le`'s hypothesis `ha`, with the genuine derivative family.

## Mathematical role

Every one of the five declarations of `Identity.lean` that carried `hLeibniz` now has a counterpart
here that does not. With `coeff_background_forcing_le_deriv` and
`Equilibrium/Bounds.thetaZeroSq_ne_top_of_pointwise_gevrey`, **both** central hypotheses of slice 5
are produced rather than assumed: the estimate runs from `ass:P07-W`, checkable pointwise Gevrey
decay of the equilibrium's derivatives, and the definition of the background forcing, with no
identity left assumed anywhere.

## Downstream users

Consumers of `Gevrey/Background/Estimate.lean` that want `Phi_alpha` certified rather than abstract.
`Identity.lean`'s originals remain the general form, taking the derivative family and the
identification as parameters.

## Compatibility notes

**What the register's diagnosis got right, and what it missed.** `MATH-P07-normseam` named the
sup-norm/ell-2 seam. That half is a *single* Mathlib rewrite
(`CoordSobolev.iteratedFDeriv_comp_toEuclid`, on
`ContinuousLinearMap.iteratedFDeriv_comp_right`): the two carriers are the same type with
equivalent norms, so the change of norm is a continuous linear equivalence, not a change of space.
What the entry did not name is a **second** ingredient, and it is the expensive one: `hLeibniz`
differentiates along a *word* while `phiOf` is indexed by a *multi-index*, so identifying them is a
permutation of the differentiation order -- Clairaut. That forces `ContDiff R inf`, because the
repo's commutation chain is stated at `inf` and **Mathlib has permutation symmetry of
`iteratedFDeriv` only for analytic functions**.

The real scalar action on the complex codomain reaches the two sides of the Leibniz rule by
different instance paths, defeq but not syntactically equal, so the assembly states the transported
Leibniz step and closes it with `exact` rather than `rw` -- the hazard AGENTS.md records.

## Deferred tasks

- **`MATH-P07-normseam`**, restated: the residue is **finite-order Clairaut**. `hsm` is
  `ContDiff R inf (srcFourier f0)` where `ass:P07-f0`(F0a) gives `C^m`; it is satisfied by every
  equilibrium anyone computes with (a Maxwellian's transform is entire) but it is not what the
  source assumes.
- **Step 1 is still assumed.** The `L1`-and-`L2` conclusion of `lem:P07-identity` enters as
  `H`/`hH` and `hwint`; discharging it needs joint measurability of the field synthesis on the mixed
  carrier plus a transported bound. Out of scope here, and it is why the equality rows are
  `partial` independently of the seam.
- No `sorry`/`admit`/`axiom`.
