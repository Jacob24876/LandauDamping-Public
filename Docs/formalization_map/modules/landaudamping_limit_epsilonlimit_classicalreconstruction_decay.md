---
module_path: LandauDamping/Limit/EpsilonLimit/ClassicalReconstruction/Decay.lean
import_path: LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Decay
namespace: LandauDamping.Limit
dependency_layer: Stability
status: production
source: cleanld
tags:
  - classical-reconstruction
  - gevrey
  - mixed-bracket
  - lattice-summability
---

# The joint Gevrey weight, and the decay class the reconstruction runs on

## Main definitions

- `HasMixedGevreyDecay` — the joint Gevrey decay class of a mixed coefficient field: continuous fibres together with `‖a k η‖ ≤ C·e^{-λ⟨k,η⟩^s}` at the project's joint weight `mixedBracket`. The Gevrey order `s` is a **parameter**, with `0 < s` the only restriction; the analytic endpoint `s = 1` is a member of the scale, not the scale.
- `fiberMass`, `fiberMassConst` — the `n`-th velocity-moment mass `∫‖η‖ⁿ‖a k η‖dη` of a lattice fibre, and its scalar majorant.

## Main theorems

- `summable_exp_neg_mul_abs_int`, `summable_exp_neg_mul_sumAbs`, `abs_coord_le_latticeNorm`, `sumAbs_le_dim_mul_latticeNorm`, `summable_exp_neg_mul_latticeNorm` — **`∑_{k ∈ ℤ^d} e^{-c|k|} < ∞`**, built by the `Fin.consEquiv` induction of `FieldBound/LatticeSummability.lean` run against the `ℓ¹` exponent, plus the crude `∑ⱼ|kⱼ| ≤ d|k|` comparison. Absent from Mathlib and from this repo, whose landed lattice sums are **Gaussian** in `|k|` and so give no comparison in this direction.
- `pow_mul_exp_neg_two_mul_le`, `integrable_pow_norm_mul_exp_neg_mul_jbr` — **`∫‖η‖ⁿe^{-c⟨η⟩}dη < ∞`** on `ℝ^d`, from `Real.pow_div_factorial_le_exp` against half the exponent on top of the landed `Background.integrable_exp_neg_mul_jbr`.
- `fiber_meas`, `const_nonneg` — the derived measurability of a fibre and the forced nonnegativity of the decay constant.
- `norm_le_split` — **the answer to the blueprint's "check, don't assume" item 1**: a single `e^{-λ⟨k,η⟩^s}` bound is simultaneously `e^{-(λ/2)⟨k⟩^s}` and `e^{-(λ/2)⟨η⟩^s}`, because `mixedBracket k η = √(1+|k|²+‖η‖²)` is joint in the two slots and `t ↦ t^s` is monotone.
- `integrable_fiber` — every velocity-polynomial moment of every lattice fibre is integrable; the exact hypothesis family `Real.contDiff_fourier` consumes.
- `fiberMass_le`, `summable_fiberMass` — the fibre masses obey a lattice-Gevrey majorant and are therefore summable over `ℤ^d`, at every moment order.
- `hasMixedGevreyDecay_gevreyProfile` — **the non-vacuity certificate at every parameter pair**: the joint Gevrey profile `a k η := e^{-λ⟨k,η⟩^s}` is itself a member of the class, at every `λ > 0` and every `s > 0`.

## Mathematical role

Stage 1 of `_formalization/r8_classical_reconstruction.blueprint.md` rests on a question the
blueprint explicitly refuses to assume: does the mixed weight used throughout this project control
the lattice mode and the velocity frequency **jointly**, or only the frequency at each fixed mode?
This module settles it — jointly, `√(1+|k|²+‖η‖²)` — and converts that one fact into the two
analytic inputs the reconstruction needs, one per direction. The consequence for the packet is
that continuity of the reconstruction in `x` costs **no separate estimate**: it is the same
hypothesis read in the other slot.

## Downstream users

`LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Synthesis` and
`LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction`, where the class is discharged at the
landed `ε`-limit representative by `EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep`.

## Compatibility notes

**The Gevrey order is a parameter, and that is forced.** An earlier version of this module fixed
the analytic endpoint `s = 1`, on the grounds that it is the form `cleanLD.tex` uses as its
*checkable pointwise* hypothesis (`eq:P07-pointwise` is literally
`|∂^β f̂⁰(ξ)| ≤ C₀e^{-λ₀⟨ξ⟩}`). That endpoint turns out to be unavailable at the object the packet
exists to invert: `LDParameters` carries `hs : P.s < P.sstar` and `hsstar : P.sstar ≤ 1`, so
`P.s < 1` **strictly**, and the pointwise bound extracted from the project's own Gevrey weight
(`EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le`) is sub-exponential rather than exponential. The
class therefore carries `s`, and the `s`-exponent tail facts it consumes are
`ClassicalReconstruction/GevreyTails.lean`. Nothing below `norm_le_split` needs `s ≤ 1`.

**The two `s = 1` tail facts are retained.** `summable_exp_neg_mul_latticeNorm` and
`integrable_pow_norm_mul_exp_neg_mul_jbr` are no longer on the path from the class to the
reconstruction — the general-`s` versions in `GevreyTails.lean` are — but they are kept as the
analytic endpoint of record, and the lattice one is strictly sharper than its `GevreyTails` sibling
at `s = 1` (it is at `|k|`, not at `⟨k⟩`, and `|k| ≤ ⟨k⟩`).

**Continuous fibres, not merely measurable.** `fiber_cont` is stated as continuity because the
lattice series of the downstream module is shown measurable in `η` through `continuous_tsum`; the
weaker `AEStronglyMeasurable` form is derived (`fiber_meas`). Every natural member of the class —
a fibre of the mixed transform of an `L¹` velocity profile — is continuous, and both exhibited
members are: the profile witness and the landed `ε`-limit representative, whose fibre continuity is
`EpsilonLimitSetup.continuous_limitCoeffRep_freq`.

**Reused rather than re-proved.** The `η`-slot bracket comparison `jbr η ≤ mixedBracket k η` is
the landed `Limit.jbr_le_mixedBracket` of `Limit/FieldUniform.lean` and the `k`-slot one is
`Background.latticeBracket_le_mixedBracket`; neither is restated here.

**Page status is `production`.** Nothing in this module is conditional: every theorem is
unqualified or takes `HasMixedGevreyDecay` as data, and the class has two exhibited members — the
generic profile at every `(λ, s)`, and the landed `ε`-limit representative at `(λ(t), P.s)`. The
page was `partial` while the second of those was missing; that was the deferral
`MATH-R8-limitCoeffRep-pointwise-decay`, now closed.

## Deferred tasks

None.
