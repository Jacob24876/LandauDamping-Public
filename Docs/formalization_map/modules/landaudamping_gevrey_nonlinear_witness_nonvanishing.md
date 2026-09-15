---
module_path: LandauDamping/Gevrey/Nonlinear/Witness/Nonvanishing.lean
import_path: LandauDamping.Gevrey.Nonlinear.Witness.Nonvanishing
namespace: LandauDamping.Nonlinear.Witness
dependency_layer: Kinetic
status: production
source: p08-energy-nonlinear-commutator
tags:
  - landau-damping
  - nonvacuity
  - gaussian
  - schwartz-space
  - sobolev-gevrey-weight
  - transport
---

# P08 Stage C slice S13a -- the nonvanishing calculus of a finite-mode Gaussian packet

Inhabiting `Nonlinear.MainData` closes nothing on its own: **the all-zero datum inhabits it too**,
measured and recorded in `MATH-P08-decomp-nonvacuity`'s own amendment. What turns the inhabitation
of `Witness.lean` into a result is a nondegeneracy conclusion about the datum's *named* objects,
and this module is the packet-level half of the calculus that conclusion is written in.

## Main definitions

None. Every declaration is a theorem.

## Main theorems

- `elt_ne_zero_of_toSchwartz`, `elt_ne_zero_of_toVel`, `elt_ne_zero_of_toVel_ne` -- a packet with one nonzero profile value has a nonzero element.
- `elt_ne_elt` -- two packets whose profiles differ at one point have different elements.
- `fieldSymbol_wit_of_mem_witT`, `sum_fieldSymbol_mul_dtSymbol` -- the field/`D_t` contraction collapses to the real pairing `<e, eta - t k>`.
- `toSchwartz_transport`, `toSchwartz_fieldMul` -- the transport's and the field multiplication's coefficients, in closed form.
- `toSchwartz_transport_isolated`, `toSchwartz_fieldMul_isolated` -- the same at a mode where one of the two field summands is annihilated by the profile's support.

## Mathematical role

**The two sides, and which one each obstacle lives on.** A packet's profile is carried on the
Fourier side as a symbol times a Gaussian, and `Packet.srcCoeffIntegral_elt` reads it there
pointwise. Four of the five closure constructors -- `mulSymbol` by `sigma_eps`, `weight` by
`W_{sigma,lam,s}`, `constMul`, and the field/transport chirp -- are plain multiplications there,
so their nonvanishing is a pointwise product of explicit factors.

`Packet.velMul gamma` is the exception. On the Fourier side it is `d^gamma_eta`, which
**annihilates the value at the origin** for `gamma != 0`. On the velocity side it is
multiplication by the real monomial `v^gamma`, nonzero off the coordinate hyperplanes;
`GaussProfile.toVel_monomialMul` is the bridge and `srcFtCLE` carries a nonvanishing statement
across in either direction.

**The one tool.** `CylinderFourier.exists_ne_zero_of_perturb` replaces every "the zero set is thin"
argument: `{u != 0}` is open and met by the line `v0 + r w`, and the line is where `q` is
controlled. Each obstacle is an instance -- `q` is a velocity monomial (perturb by the indicator of
the vanishing coordinates), an affine function of the frequency (perturb along its gradient), or a
difference of Sobolev-Gevrey weights (perturb along the field mode). Nothing here needs a Hermite
polynomial or a zero-set estimate.

**The transport in closed form.** `L u = sum_j F_{eps,j}(t, z+tv) . D_t,j u` becomes
`(L P)^_k(eta) = sum_{e in {l0,-l0}} <e, eta - t k> . P^_{k-e}(eta - t e)`: the whole `D_t`/field
contraction collapses into a real pairing, because the two factors of `i` cancel and the shift
`(eta - te) - t(k-e) = eta - tk` is `dtSymbol_shift`.

## Downstream users

`Witness/Nondegeneracy.lean` and `Witness/HermiteNonvanishing.lean`, and through both
`Witness.lean`'s `witness_nondegenerate`.

## Compatibility notes

**The general-purpose half of this module was promoted on 2026-08-09 and is no longer here.** The
`PROM-P08-base` batch moved ten declarations to `AnalysisBase`, unchanged and under the same names,
in the same round trip that deleted them from this repository:

- `eventually_ne_nhdsNE`, `eventually_affine_ne_zero`, `exists_ne_zero_of_perturb` and the four
  `GaussProfile` crossing/monomial lemmas (`toVel_ne_zero_of_toSchwartz_apply`,
  `exists_toSchwartz_ne_zero`, `toVel_ne_zero_of_apply`, `toVel_monomialMul_ne_zero`) are now
  `AnalysisBase/HarmonicAnalysis/GaussProfileNonvanishing.lean`, imported by this file directly;
- `rpow_mul_exp_strictMono`, `sobolevGevreyWeight_ne_of_mixedBracket_ne` and
  `mixedBracket_ne_of_sq_ne` are now in
  `AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/Weight.lean`, which reaches this file
  transitively.

Downstream call sites in `Witness/Nondegeneracy.lean` and `Witness/HermiteNonvanishing.lean` are
unchanged, because every name and every namespace is unchanged. *(The `## Main theorems` list above
carried all ten until that date, and the `## Deferred tasks` section carried the promotion as
owed.)*

**`real_inner_euclidean` was deleted on 2026-08-10, and it was never promoted.** From 2026-08-09 to
2026-08-10 this module still declared `CylinderFourier.real_inner_euclidean (a b) :
(inner ℝ a b : ℝ) = ∑ i, a i * b i`, and both the `## Main theorems` list above and this section
said it "did not go with them, and that is deliberate" -- deliberate because `AnalysisBase` already
proves the identical statement as `CylinderFourier.real_inner_euclidean_eq_sum`
(`Cylinder/SourceNormalized/Words.lean`, by polarization), so promoting it would have added a second
name for one lemma rather than moved anything, and because *deleting* it is a proof edit at its one
call site that the promotion round trip's safety argument forbade. That constraint expired with the
round trip. The declaration is gone and `sum_fieldSymbol_mul_dtSymbol`'s final `rw` now names
`real_inner_euclidean_eq_sum`, which resolves unqualified through the `open CylinderFourier` and
reaches this file transitively. The two proofs were never the same argument -- the deleted copy
closed by `simp [PiLp.inner_apply, real_inner_eq_re_inner, RCLike.inner_apply, mul_comm]` and the
base library's docstring records that the `RCLike.inner_apply` route does not fire there -- so the
call site was re-elaborated against the base lemma rather than assumed interchangeable. Register:
`HYG-P08-inner-euclidean-dup`, now closed.

**`Packet.elt_ne_zero_of_toSchwartz` carries no mode-set side condition.** A mode outside `S`
carries the zero profile, so a nonzero profile value *proves* the mode is in `S`; this removes all
mode-set bookkeeping from the `!= 0` clauses downstream.

**The `witT`-indexed lemmas mention the witness's own potential `witW` and density `witRho`.**
They are stated here rather than in `Witness/Nondegeneracy.lean` because they are statements about
an arbitrary packet, not about the datum; only the *field* is the witness's.

## Deferred tasks

None. The one item this section carried -- **`real_inner_euclidean` is a duplicate of a landed
`AnalysisBase` lemma and should be deleted in its favour**, whose one call site is
`sum_fieldSymbol_mul_dtSymbol`'s final `rw`, so that removing it is a proof edit the promotion round
trip was not permitted to make -- was discharged on 2026-08-10. See the compatibility note above;
`HYG-P08-inner-euclidean-dup` is closed. <!-- HYG-P08-inner-euclidean-dup -->
