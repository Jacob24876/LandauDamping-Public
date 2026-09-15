---
module_path: LandauDamping/Limit/EpsilonLimit/PointwiseGevrey.lean
import_path: LandauDamping.Limit.EpsilonLimit.PointwiseGevrey
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: production
source: cleanld
tags:
  - epsilon-limit
  - gevrey
  - pointwise-decay
  - classical-reconstruction
---

# The joint Gevrey decay of `limitCoeffRep`, and its fibre continuity

## Main theorems

- `EpsilonLimitSetup.continuous_regZeroMoment_freq` — each regularized zeroth-moment fibre is continuous in the velocity frequency: `RegClass.hareg` is smoothness in the sup-normed chart `X d`, transported by `continuous_of_comp_xToEuclidean`.
- `EpsilonLimitSetup.tendstoUniformlyOn_regZeroMoment_freq` — the convergence to the limiting representative is **uniform in `η`**; the same landed estimate as the horizon-uniformity, read in the `η` slot, because the majorant of `norm_regZeroMoment_sub_le_uniform` depends on the two scales alone.
- `EpsilonLimitSetup.continuous_limitCoeffRep_freq` — **the limiting fibre is continuous in the velocity frequency**, as a uniform limit of continuous functions. This is the measurability input the double Fourier inversion consumes at every step, and the one property of `limitCoeffRep` that the decay bound does not supply.
- `EpsilonLimitSetup.gevreyWeight_mul_norm_limitCoeffRep_le` — the Gevrey-weighted sup bound at the limit: `⟨k,η⟩^{σ−d}·e^{λ(t)⟨k,η⟩^s}·‖â₀(t,k,η)‖ ≤ C_sup(d,⌊m⌋,λ(t),s,σ−d)·M`.
- `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le` — **the deliverable**: `‖â₀(t,k,η)‖ ≤ gevreySupConst d P t M · e^{−λ(t)·⟨k,η⟩^{P.s}}` at every horizon time, lattice mode and velocity frequency.

## Mathematical role

`PointwiseGevrey/Regularized.lean` establishes the Gevrey pointwise bound at the regularized
profiles, uniformly in the regularization scale. Since the right-hand side does not mention `ε`,
and the regularized zeroth moments converge to `EpsilonLimitSetup.limitCoeffRep` **pointwise** at
every frequency (`regZeroMoment_tendsto_limitCoeffRep`), the bound passes to the limit unchanged.
That closes the estimate half of the deferral `MATH-R8-limitCoeffRep-pointwise-decay`.

**No a.e.-bridge is used, and none is needed.** The register entry's own identified route ran
through `limitCoeffRep_ae_eq_xlowCoeffRep`, transferring the carrier's `L²` Gevrey control to the
pointwise representative — and correctly observed that no a.e. class determines a pointwise bound.
The resolution is that the transfer is unnecessary: the estimate is proved at the *regularized*
profiles, where the class data live, and `limitCoeffRep` is a pointwise limit of those, so passing
to the limit is a limit of scalars rather than a transfer between a.e.-classes. A bound that holds
at every `ε` at a fixed `(k, η)` holds at the limit at that `(k, η)`.

The second half of the module is the **continuity of the limiting fibre in `η`**, which is not
implied by the decay bound and is proved separately. It reuses the fact that
`norm_regZeroMoment_sub_le_uniform`'s scalar majorant depends on the two scales alone — not on the
time, the mode or the velocity frequency — so the convergence is uniform in `η` as well as in `t`,
and each regularized fibre is smooth. `uniformCauchySeqOn_regZeroMoment_index`
(`Limit/EpsilonLimit/PointwiseRep.lean`) is the landed uniform-Cauchy estimate generalized to an
arbitrary family of horizon points so that it can be read in either slot.

## Downstream users

- `Limit/EpsilonLimit/ClassicalReconstruction.lean` —
  `EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep` bundles the decay bound and the fibre
  continuity into membership of `HasMixedGevreyDecay`, which makes both Checkpoint-1 statements
  (`C^∞` in `v`, continuous in `x`) unconditional at the object the packet actually inverts.

## Compatibility notes

**The Gevrey order is `P.s`, not `1`.** `LDParameters` forces `P.s < P.sstar ≤ 1` strictly, so the
analytic endpoint is not what this project's energy carries, and the decay delivered here is
sub-exponential. That is why `HasMixedGevreyDecay` carries the order as a parameter and why
`ClassicalReconstruction/GevreyTails.lean` exists.

**The constants are per-time, not horizon-uniform.** Both `gevreySupConst d P t M` and the rate
`λ(t)` move with `t`. Nothing here supplies a single pair valid on all of `[0,T]`, which is what a
joint `t`-statement about the reconstruction would need; see the "what is not here" section of
`ClassicalReconstruction.lean`.

**No `alignment:` rows.** The statement being proved has no label in `cleanLD.tex`: the source
assumes pointwise Gevrey decay of its Fourier data as a hypothesis (`eq:P07-pointwise` is the
analytic-endpoint version of exactly this shape), whereas here it is *derived* from the landed
`ε`-limit bundle. The page `source:` records which development the module belongs to.

## Deferred tasks

None. `MATH-R8-limitCoeffRep-pointwise-decay` is closed by
`EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le` together with
`EpsilonLimitSetup.continuous_limitCoeffRep_freq`.
