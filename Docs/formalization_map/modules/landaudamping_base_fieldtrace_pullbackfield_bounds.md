---
module_path: LandauDamping/Base/FieldTrace/PullbackField/Bounds.lean
import_path: LandauDamping.Base.FieldTrace.PullbackField.Bounds
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
alignment:
  - label: lem:P00A-pullback-chain-rule
    declaration: pullback_coordDerivX_v
    status: proved
    divergence: the packet's lemma is first-order only and states both halves at once,
      grad_v G = t (grad_x Phi)(z+tv) and grad_z G = (grad_x Phi)(z+tv); this row is the
      velocity half and the next is the position half. The packet asks Phi in C^{m+1} on
      the torus; Lean asks only Differentiable R Phi on X d = R^d, so the hypothesis is
      weaker and no periodicity is used. The lemma's two further displays,
      namely eq:P00A-Dt-annihilates-pullback and eq:P00A-shifted-div-free, have their
      own rows below.
  - label: eq:P00A-chain-rule
    declaration: pullback_coordDerivX_v
    status: proved
    divergence: the displayed velocity half of the lemma above. Same hypothesis
      weakening.
  - label: eq:P00A-chain-rule
    declaration: pullback_coordDerivX_z
    status: proved
    divergence: the displayed position half of the same equation; one label, two
      declarations, because the packet writes the two gradients in a single display.
  - label: eq:P00A-Dt-annihilates-pullback
    declaration: shiftedVelocityDeriv_pullback_eq_zero
    status: proved
    divergence: exact, no constant. Stated componentwise (the j-th component of Dt G
      vanishes for every j) rather than as a vanishing gradient, matching the repo's
      shiftedVelocityDeriv, which is indexed by j by construction; quantifying over j
      is the same statement. Scalar Phi, as in the packet.
  - label: eq:P00A-shifted-div-free
    declaration: shiftedDivergence_pullback_eq_zero
    status: proved
    divergence: the packet's vector-valued form, for an arbitrary C^d-valued Phi with
      differentiable components rather than only for the field. The source states this
      case only at the field; it is stated generally here because the packet does, and
      shiftedDiv_pullbackField_eq_zero is the instance.
  - label: prop:P00A-main-pullback-field
    declaration: pullbackField_WNinf_bound
    status: proved
    divergence: the packet writes sup over 0 <= t <= T of the W^{N,inf}_{z,v} norm;
      Lean binds the constant outside the time quantifier and states the bound for
      every t in Icc 0 T, the constants-uniform-by-type reading of the same
      inequality. The data hypothesis is the M008.a bundle (fibre measurability plus
      MixedCoeffL2) rather than the packet's bare h in L^2, inherited from
      field_WNinf_bound. The norm is ENNReal-valued, so the right-hand side is
      ENNReal.ofReal (C * mixedL2Norm a). The kernel-decay hypothesis
      of eq:P00A-W-assumption is kept literal as hW, and its side condition
      gamma_W >= 0 is passed through to field_WNinf_bound, which never consults it. The
      proposition's second display eq:P00A-main-shifted-div has its own row.
  - label: eq:P00A-main-pullback-field
    declaration: pullbackField_WNinf_bound
    status: proved
    divergence: the displayed inequality of the proposition above; the two rows differ
      only in which of the packet's two labels they cite. Same divergences apply.
  - label: eq:P00A-main-field-bound
    declaration: pullbackField_WNinf_bound
    status: proved
    divergence: the packet's headline restatement of the same bound, at line 19 of the
      packet, character for character the same display as eq:P00A-main-pullback-field
      apart from naming the datum f rather than h. The Stage-5 blueprint assigned this
      label to slice 8's field_WNinf_bound, which is a bound on the field in
      W^{N,inf}_x, not on the pullback in W^{N,inf}_{z,v}; opening the label moved it
      here. Same divergences as the row above.
  - label: eq:P00A-main-shifted-div
    declaration: shiftedDiv_pullbackField_eq_zero
    status: proved
    divergence: exact, no constant, and stated for every t in Icc 0 T and every (z,v)
      rather than as an identity of functions. Carries the same D7 and M008.a
      hypothesis bundle as the bound above, because the C^1 regularity of the field
      components is what makes the identity true and that regularity comes from L5.
  - label: eq:P00A-field-difference
    declaration: pullbackField_lipschitz_diff
    status: proved
    divergence: the packet writes sup over t of the W^{N,inf}_{z,v} norm of
      F[h1] - F[h2]; Lean binds the constant outside t and states it for every t in
      Icc 0 T, and the constant is literally the one L7 returns. Slice 8 recorded this
      label partial against field_sub, which proves only the linearity half; this is
      the norm half and the proved row. The difference is written as the pointwise
      difference of the two pullbacks rather than as the pullback of the difference,
      the two being identified inside the proof by pullbackField_sub.
tags:
  - field-trace
  - pullback-field
  - phase-space-sobolev
  - shifted-divergence
  - free-transport
  - lipschitz
  - d1-quarantine
  - landau-damping
---

# The pullback field: phase-space bound, divergence identity, Lipschitz continuity

P00A's `L7`/`M011`, `L8`/`M012`, `L9`/`M013`. Eight declarations, arriving with Phase 4 Stage 5
slice 9, and **ten `alignment:` rows** -- the densest page in the stage, because the packet states
this material as four labelled displays plus a lemma with four clauses.

## Main theorems

- `pullback_coordDerivX_v`, `pullback_coordDerivX_z` -- the `C^1` first-order chain rules,
  `eq:P00A-chain-rule`.
- `shiftedVelocityDeriv_pullback_eq_zero` -- `eq:P00A-Dt-annihilates-pullback`: the shifted
  velocity derivative `Dt = grad_v - t grad_z` annihilates any affine pullback.
- `shiftedDivergence_pullback_eq_zero` -- `eq:P00A-shifted-div-free`, its vector-valued form.
- `pullbackField_WNinf_bound` -- **`L7`/`M011`**, the stage's phase-space deliverable.
- `shiftedDiv_pullbackField_eq_zero` -- **`L8`/`M012`**, the divergence-free identity.
- `pullbackField_sub` -- `M013`, the pullback is subtractive in the data.
- `pullbackField_lipschitz_diff` -- **`L9`/`M013`**, the Lipschitz difference bound.

Nothing is `private`.

## Neither bound is an estimate

`L7` is the chain rule plus one scalar inequality. `pullback_iteratedPhaseDeriv` rewrites
`d_z^alpha d_v^beta F` as `t^{|beta|} (d_x^{alpha+beta} E)(z + t.v)`; the derivative factor is
bounded by slice 8's `field_WNinf_bound` **at the single point** `z + t.v`, since `|alpha+beta| <=
N`; and `t^{|beta|} <= (max 1 T)^N` for `t` in `[0,T]`. The constant is `(max 1 T)^N * C_{L5}`,
one multiplication.

`L9` is `L7` at the difference `a1 - a2`, which is `L^2` by `MixedCoeffL2_sub`. It reports the
**same** constant, which is what the packet's "the same `C`" means.

## The `Q-LA-6` step costs nothing, and that is worth being precise about

"Sup over unbounded `v` reduces to sup over the torus" reads like the hard part of `L7`. It is not
a step at all. `W^{N,inf}_{z,v}` is an `iSup` over all of `(z,v)`-space; `W^{N,inf}_x` is an `iSup`
over all of `x`-space; and the chain rule sends each `(z,v)` to the *single* point `z + t.v` of
`x`-space. So the reduction is `le_supSobolevNorm` at that point -- a projection out of an `iSup`.

Consequently **no compact `v`-support is assumed anywhere, and `fourierMode_periodic` is never
needed.** The deferred task recorded in `Base/FieldTrace/Field.lean` -- that slice 9 might need
`fourierMode_periodic` and its dependencies from the source's `FourierModes.lean` -- **is
discharged without porting anything.** The periodicity of the field is true but irrelevant to
this bound.

## The constant is not uniform in epsilon

`C` is bound outside `a` and `t` and depends only on `d, epsilon, q, gamma_W, C_W, T, N`. It blows
up as `epsilon` decreases to zero, which the packet's opening paragraph declares intended ("No
estimate in this packet is intended to be uniform as eps decreases to 0").

## Two labels arrived from slice 8, and the arrival was checked

The blueprint's label table put `eq:P00A-main-field-bound` and `eq:P00A-field-difference` on slice
8's `field_WNinf_bound`. Opening them (packet lines 19 and 230) shows both are stated on the
**pullback** `F_eps[f](t,z,v) = E_eps[f](t,z+tv)` in `W^{N,inf}_{z,v}`:

- line 19 is character for character the display at line 214, `eq:P00A-main-pullback-field`, so it
  is the packet's headline restatement of *this* proposition;
- line 230 is the difference estimate, whose linearity half slice 8 recorded `partial` against
  `field_sub`, with the `proved` row explicitly deferred to here.

Both obligations are discharged above. Re-reading the packet at the point of writing the rows also
sharpened `lem:P00A-pullback-chain-rule`: the labelled lemma is **first-order only**, so its rows
go on the `C^1` corollaries here and `ChainRule`'s iterated identity carries no label at all --
it is the unlabelled `S4`/`M005`, stronger than anything the packet states.

## Migration notes

- **`shiftedDivergence_pullback_eq_zero` is stated more generally than the source does.** The
  source proves the vector case only at the field, inline inside
  `shiftedDiv_pullbackField_eq_zero`. The packet states `eq:P00A-shifted-div-free` for an arbitrary
  vector-valued pullback, so it is stated that way here (three lines) and the field version is the
  instance. This is the only place in slice 9 where the Lean is deliberately more general than the
  source rather than equally so.
- **`Complex.real_smul` does not `rw` here.** The first-order chain rules are stated for a general
  normed space `F`, so at `F = C` the `t . x` in the goal carries the `NormedSpace R C` scalar
  action rather than `Complex`'s own, and the two are defeq but not syntactically equal --
  `rw [Complex.real_smul]` reports "did not find an occurrence" on a goal that visibly contains
  `t . x`. `sub_eq_zero_of_eq Complex.real_smul` closes it, since `exact` checks up to defeq. A
  seam worth remembering: a lemma stated over general `F` and used at `C` will not always match
  `C`-specific simp lemmas syntactically.
- **`|k| = latticeNorm k`** in the kernel-decay hypothesis `D7`, in place of the source's
  `Real.sqrt (latticeFreqSq k)`; the Stage-4 re-typing, threaded through unchanged.
- **`hgammaW : 0 <= gamma_W` is passed through, not used.** It reaches `field_WNinf_bound`, which
  retains it as `_hgammaW` for faithfulness to `D7` and never consults it (`L4` holds for every
  real exponent). Seventh and eighth appearances of that unused source hypothesis in Phase 4, in
  `pullbackField_WNinf_bound` and `pullbackField_lipschitz_diff`.
- **`pullbackField_sub` needs no bound at all** -- it is `field_sub` precomposed with `z + t.v` --
  but is stated with the full `D7` signature, because `field_sub` itself carries those hypotheses.
- **The `C^1` corollaries stay at `Differentiable R`**, not `ContDiff R inf`, matching the source
  and `lemma_006`. `shiftedDiv_pullbackField_eq_zero` therefore asks `field_component_contDiff` for
  `N = 1`, even though the field is `C^inf`.

## Downstream users

Stage 7 (`lemma_006` and the fixed-point argument) consumes all three deliverables:
`pullbackField_WNinf_bound` is the phase-space regularity input, `shiftedDiv_pullbackField_eq_zero`
is what makes the transport term divergence-free, and `pullbackField_lipschitz_diff` is the
contraction estimate. Nothing inside Stage 5 uses this module.

## Compatibility notes

- Imports `Mathlib` and `Base/FieldTrace/PullbackField/ChainRule`.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/PullbackField.lean` lines 436-635 at
  TestProject tag `phase4-reference` (`d806e17`), modulo the deviations above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **Not a promotion candidate.** Every declaration here mentions `field`, `pullbackField` or
  `MixedCoeffField`, so the whole module is packet-specific. Its `ChainRule` dependency is the
  promotion candidate.
- `#print axioms` on `pullbackField_WNinf_bound` and `shiftedDiv_pullbackField_eq_zero` is part of
  the Stage-5 close gate; both are clean as of slice 9.
