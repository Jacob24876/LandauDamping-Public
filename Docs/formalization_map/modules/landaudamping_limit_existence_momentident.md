---
module_path: LandauDamping/Limit/Existence/MomentIdent.lean
import_path: LandauDamping.Limit.Existence.MomentIdent
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
source: p15-epsilon-limit-scattering
alignment:
  - label: eq:reg-profile
    declaration: iteratedCoordDerivX_regProfileRhsZero_momentOf
    status: partial
    divergence: "The identification `d_eta^beta` of the `alpha = 0` vector field equals
      `i^{|beta|} . regProfileRhs … beta`, i.e. that the label's right-hand side at index `beta`
      really IS the `beta`-th velocity moment of the label's right-hand side at index `0`. It is
      conditional on two ADDED hypotheses the source does not state — `ContDiff R inf` of the
      generating field's velocity fibres and of the equilibrium's — which are standing data of this
      development under GATE P20b-B; the source's datum class `def:P00-Xast` supports only finitely
      many velocity derivatives, so the all-order smoothness is a strengthening of the source's
      hypothesis, following landed practice for every `iteratedCoordDerivX` identification in this
      repository."
tags:
  - landau-damping
  - p20b
  - reg-profile
  - existence-theory
  - moment-hierarchy
  - smoothness
---

# `LandauDamping/Limit/Existence/MomentIdent.lean`

P20b **Layer I2** — the identification. Blueprint item 12, and it is the whole of what
`DEC-P20-moment-construction` called *the identification*.

## Main theorems

- `contDiff_gradVCoeff_zero_fibre` — the equilibrium's zeroth velocity-gradient fibre is `C^inf`
  whenever the equilibrium's is. `gradVCoeff f0 0 j = i . eta_j . f0_0`, the remainder's coefficient
  `(0 : C)` killing the second summand. Extracted from the landed
  `Limit.gradVComm_of_reg_field`'s internal scaffolding, which is not exported and which Layer I4's
  hypothesis package needs again.
- `contDiff_regBg_fibre`, `contDiff_regProfileRhsZero_fibre` — smoothness of the background term's
  and of the whole `alpha = 0` vector field's velocity fibres, which is what makes the additivity of
  `iteratedCoordDerivX` on the difference legitimate (the operator is total, so linearity is **not**
  free).
- `iteratedCoordDerivX_regProfileRhsZero_momentOf` — **item 12.** `d_eta^beta` of the `alpha = 0`
  vector field is `i^{|beta|}` times the vector field at index `beta`, evaluated at the moment
  family of the generating field.

## Mathematical role

Both halves were already landed at every multi-index — that is blueprint §0.2's measurement — so
this module is their composition: the background half is `Limit.gradVComm_of_reg_field` (P20 Layer A)
and the quadratic half is `Limit.iteratedCoordDerivX_regQuad_momentOf` (P20 Layer E). Nothing here is
per-index work. It is the identity that turns Layer I2's per-order estimates into statements about
one field's `eta`-derivatives, and hence the identity the Duhamel formula of Layer I5 differentiates.

## Downstream users

`Limit/Existence/Budget.lean` (import chain), and blueprint items 23 and 26 — the hypothesis package
and the graded Duhamel identity.

## Compatibility notes

- ⚠ **Binder trap, measured at the P20b re-issue.** The landed
  `Limit.iteratedCoordDerivX_regQuad_momentOf` (`Interchange.lean:197`) binds its **sample time** as
  `(t r : ℝ)` — an `r` that is *not* the window radius. Every Layer I5–I7 declaration of this packet
  carries a window radius also called `r`, so the two collide at every call site. The sample time is
  called `u` here and the landed lemma's `r` slot is passed positionally. Blueprint risk R-A0b; the
  same hazard P20a caught in `duhamel_unique` and repaired by renaming.
- No base time appears: both sides are evaluated at one instant `t`, and the generating field is
  sampled at an unrelated instant `u`.

## Deferred tasks

None of its own.
