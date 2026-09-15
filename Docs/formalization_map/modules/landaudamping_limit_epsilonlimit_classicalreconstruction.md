---
module_path: LandauDamping/Limit/EpsilonLimit/ClassicalReconstruction.lean
import_path: LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - fourier-inversion
  - epsilon-limit
  - regularity
---

# The classical physical-space reconstruction `F`, and its separate regularity

## Main definitions

- `latticeProfile` — the `k`-leg of the double inversion: `∑'_k a(k,η)·e_k(z)` at a fixed velocity frequency.
- `latticeTermBound`, `latticeProfileConst` — the `z`- and `η`-free majorant of the `k`-th term, and its total mass.
- `profileReconstruction` — **the double Fourier inversion**, in the blueprint's order: the lattice series in `k` followed by the continuous inverse transform in `η`.
- `reconstruction` — the blueprint's `F (t) (x) (v)`, for a time-indexed coefficient family.
- `pullbackReconstruction` — the free-transport pullback `F` at the characteristic point `x − t·v`; defined for Stages 3–4, with no regularity claimed.
- `EpsilonLimitSetup.classicalReconstruction` — `F` at the landed `α = 0` representative `limitCoeffRep`.

## Main theorems

- `summable_latticeTermBound`, `norm_latticeTerm_le`, `summable_latticeTerm` — the lattice series converges absolutely, with a majorant uniform in both the position and the velocity frequency.
- `norm_latticeProfile_le` — **the lattice profile inherits the velocity-frequency decay of the coefficient field**, with a position-uniform constant: the `k`-summation costs a finite factor and leaves `e^{-(λ/2)⟨η⟩^s}` untouched, precisely because `mixedBracket` is joint.
- `continuous_latticeProfile_freq`, `continuous_latticeProfile_pos` — continuity of the lattice series in the velocity frequency and in the position, both from the same `z`- and `η`-free majorant.
- `integrable_pow_norm_mul_latticeProfile`, `integrable_latticeProfile` — every velocity-polynomial moment of the lattice profile is integrable, uniformly in the position.
- `latticeProfile_def`, `profileReconstruction_def`, `reconstruction_def`, `EpsilonLimitSetup.classicalReconstruction_def` — the `rfl` unfoldings.
- `hasMixedGevreyDecay_limitCoeffRep` — **the landed `ε`-limit representative belongs to the decay class**, at `(C, λ, s) = (gevreySupConst d P t M, λ(t), P.s)`: the two nontrivial fields are `EpsilonLimitSetup.continuous_limitCoeffRep_freq` and `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le`, both from `Limit/EpsilonLimit/PointwiseGevrey.lean`. This is what makes both Checkpoint-1 statements unconditional at the object the packet exists to invert.
- `contDiff_profileReconstruction`, `contDiff_reconstruction_velocity`, `EpsilonLimitSetup.contDiff_classicalReconstruction_velocity` — **blueprint item 2**: `F(t,x,·) ∈ C^∞(ℝ^d)`, from the joint decay through the Paley–Wiener bridge of `Synthesis.lean`. The `EpsilonLimitSetup` form takes **no decay hypothesis**, only `t ∈ [0,T]`.
- `continuous_profileReconstruction_position`, `continuous_reconstruction_position`, `EpsilonLimitSetup.continuous_classicalReconstruction_position` — **blueprint item 3**: `F(t,·,v)` is continuous on the periodic box, by uniform convergence of the lattice series followed by dominated convergence in the `η`-integral. The `EpsilonLimitSetup` form again takes no decay hypothesis.

## Mathematical role

Stage 1 of `_formalization/r8_classical_reconstruction.blueprint.md` (items 1–3, and **only**
those). Per that packet's scoping, confirmed exhaustively, `EpsilonLimitSetup.limitCoeffRep t` is
`F`'s own mixed Fourier transform — not the density and not a moment of `F` — so what R8 needs is a
Fourier *inversion* applied to one already-continuous function, not an extension of the retained
velocity-moment hierarchy and not a Gevrey-in-`v` existence theory. This module performs that
inversion and establishes the two directions of Checkpoint 1 that are genuinely separate
statements.

The `x`-direction is the packet's flagged risk, and it resolved **free**: because
`mixedBracket k η = √(1+|k|²+‖η‖²)` is joint (see `Decay.lean`), the very hypothesis that runs the
`v`-direction supplies the lattice summability the `x`-direction needs, with no estimate of its
own.

## Downstream users

Stages 2–4 of the R8 packet (joint `C¹`, density/field identification, the everywhere physical
PDE). Nothing consumes it yet.

## Compatibility notes

**Reused rather than re-proved.** The modulus of the lattice character is the landed
`FieldTrace.norm_fourierMode` (`Base/FieldTrace/FieldBound/ModeDerivatives.lean`) and its
smoothness is `FieldTrace.fourierMode_contDiff` from the same module; neither is restated here.

**Target type is `ℂ`, not `ℝ`.** `cleanLD.tex`'s classical-solution definition (`:85-103`) has a
real `f(t,x,v)`. `MixedCoeffField` is `ℂ`-valued and no Hermitian symmetry
`a(−k,−η) = conj a(k,η)` is landed for `limitCoeffRep`, so reality of the inversion is not
available and is not asserted. Register entry `MATH-R8-reconstruction-real-valued`.

**`C^∞`, not real-analytic.** Blueprint item 2 describes the conclusion as "genuinely smooth
(real-analytic-type)"; what is proved is `ContDiff ℝ ∞`, through Mathlib's `Real.contDiff_fourier`.
That is strictly stronger than what `cleanLD.tex`'s classical-solution definition asks for (`C¹`),
and strictly weaker than real-analyticity. At the Gevrey order `s = P.s < 1` that the landed
`ε`-limit actually supplies, analyticity is in fact **false** in general, so `C^∞` is not merely
what is proved here but what is available; nothing downstream in this packet wants more.

**Joint `C¹_{t,x,v}` is absent on purpose.** The blueprint is explicit that joint regularity is new
argument work, not a corollary of the separate directions, and Checkpoint 1 forbids shortcutting
it. Nothing here combines the three variables, and no statement below implies the joint one.

**The free-transport shift carries no regularity here.** `pullbackReconstruction` is defined
because Stages 3–4 need it (it is where `bareTrace`'s characteristic line `η = tk` lands), but its
velocity variable occurs in *both* slots, so even its `v`-smoothness is a joint statement about
`(z,v)` — Stage 2's business.

**The `t`-direction is a Checkpoint-1 clause that is NOT delivered here, and the blueprint's
attribution of it to a landed lemma is wrong.** What is landed
(`EpsilonLimitSetup.continuousOn_limitCoeffRep`) is continuity in `t` of the *coefficient* at each
fixed `(k, η)`. Transporting that to `F` needs the decay constants to be uniform over the horizon
— a strictly stronger hypothesis than items 2 and 3 use — plus a dominated-convergence step in `t`
inside the velocity integral. Both are now supplied by R8 Stage 2
(`Limit/EpsilonLimit/JointRegularity/Uniform.lean` and `.../JointRegularity/Continuity.lean`), and
the transported statement is `EpsilonLimitSetup.continuousOn_classicalReconstruction_time`; the
register entry `MATH-R8-reconstruction-time-continuity` is closed there, not here.

**Page status is `production`.** It was `partial` while the `EpsilonLimitSetup.*` statements took
the decay class at `limitCoeffRep` as an undischarged hypothesis.
`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep` discharges it out of
`Limit/EpsilonLimit/PointwiseGevrey.lean`, so both Checkpoint-1 corollaries are now unconditional
statements about the landed `ε`-limit. The `t`-direction remains absent, but it is absent as a
*missing statement*, not as an undischarged hypothesis on a landed one.

**The decay constants of this module are per-time.** `hasMixedGevreyDecay_limitCoeffRep` holds at
each horizon time separately, with `C = gevreySupConst d P t M` and rate `λ(t)`; both move with
`t`. A joint `t`-statement needs a single pair valid on all of `[0,T]`, and that is what
`Limit/EpsilonLimit/JointRegularity/Uniform.lean`'s
`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon` supplies, at
`(gevreySupConst d P 0 M, lam P T)`.

**Joint `C¹_{t,x,v}` is available**, in
`Limit/EpsilonLimit/JointRegularity/TimeContinuity.lean`
(`EpsilonLimitEquationSetup.contDiffAt_one_classicalReconstruction_prod`), on the *open* horizon
`(0,T)`. It was blocked when Stage 2 first landed, by the missing pointwise decay bound on
`unregProfileRhs` (`MATH-R8-time-derivative-decay`); that bound is
`JointRegularity/RhsDecay.lean`. Stage 2 itself delivers joint `C⁰_{t,x,v}` on the closed horizon
and joint `C¹` in `(x,v)` with the derivative continuous in all three variables.

## Deferred tasks

- `MATH-R8-reconstruction-real-valued` — the reconstruction is `ℂ`-valued where the source's
  classical solution is real; a Hermitian-symmetry hypothesis on the coefficient field would give
  reality.
- `MATH-R8-inversion-order-bridge` — the Fubini identity
  `profileReconstruction a z v = ∑'_k velocitySynthesis (a k) v · e_k(z)`, i.e. that the two
  orders of the double inversion agree. Not needed by Stage 1 and not proved here.
