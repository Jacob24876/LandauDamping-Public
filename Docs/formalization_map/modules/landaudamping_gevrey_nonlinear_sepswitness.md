---
module_path: LandauDamping/Gevrey/Nonlinear/SepsWitness.lean
import_path: LandauDamping.Gevrey.Nonlinear.SepsWitness
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: def:P08-Seps
    declaration: srcFourier_fiberCoeff_of_srcRealizes
    status: partial
    divergence: the regularized profile is not constructed as an operator applied to the profile; it
      is the `L^2` element `Psi` produced by the bounded-multiplier theorem
      (`CylinderFourier.exists_unique_realizes_of_bound`) at the **dilated** symbol
      `(k, zeta) |-> sigma_eps(k, 2 pi zeta)`, characterized by
      `CylinderFourier.srcRealizes` rather than by a formula, and the conclusion is the fibrewise
      identity `srcFourier (fiberCoeff Psi k) = sigma_eps(k, .) * srcFourier (fiberCoeff h k)` rather
      than `def:P08-Seps` as an identity of fields. Two integrability hypotheses are added that the
      source does not state - `Integrable (fiberCoeff h k)` and `Integrable (fiberCoeff Psi k)` - and
      they are load-bearing rather than decorative: `srcRealizes` gives the identity only a.e. in the
      frequency, and the upgrade to the pointwise `forall zeta` that slice 4's `hSeps` requires is by
      continuity of both sides, which is what the two `L^1` hypotheses buy. The second of them is
      **not provable from the construction**, since `Psi` is only an `L^2` class, so it remains a
      hypothesis on the caller; see the register entry `MATH-P08-Seps-fibre-L1`.
tags:
  - regularizer
  - bounded-multiplier
  - realizes
  - dilated-symbol
  - ae-to-pointwise
  - continuity-upgrade
---

# `S_eps` exists: the regularized fibre that slice 4 quantifies over

Every statement of slice 4 (`Nonlinear.srcFourierVelocityMul_sepsSymbol_expand`,
`Nonlinear.sepsSymbol_mul_srcFourierVelocityMul`) takes the profile fibre `phi` and the regularized
fibre `psi` as **separate** arguments linked by
`hSeps : forall zeta, srcFourier psi zeta = sigma_eps(k, zeta) * srcFourier phi zeta`, and nothing in
either repository constructed such a `psi` from a profile. That is the register entry
`MATH-P08-Seps-witness`; this module constructs it.

## Main definitions

- `sepsSrcSymbol` -- the Gaussian regularizer `sigma_eps` as a *source-normalized* mixed symbol on
  `CoeffIndex d d`.

## Main theorems

- `sepsSrcSymbol_apply`, `norm_sepsSrcSymbol_dilate_le_one` -- the unfolding, and the bound by `1` at
  **every** frequency, which is the hypothesis `boundedMultiplier` needs and the reason this
  construction is available at all.
- `aestronglyMeasurable_sepsSrcSymbol_dilate` -- measurability of the dilated symbol on
  `coeffMeasure d d`; the lattice factor is countable, so this reduces to smoothness in the velocity
  frequency.
- `exists_unique_srcRealizes_seps` -- **`S_eps` exists on `L^2`, and is unique**: for every profile
  there is a unique `Psi` whose source-normalized mixed coefficients are `sigma_eps` times those of
  the profile.
- `norm_le_of_srcRealizes_seps` -- `S_eps` is a contraction, `||Psi|| <= ||h||`, because
  `sigma_eps <= 1`.
- `continuous_srcFourier` -- the source's velocity transform of an `L^1` function is continuous.
- `srcFourier_fiberCoeff_of_srcRealizes` -- **`hSeps`, discharged**, at every frequency.
- `exists_seps_fibre_pair` -- the witness packaged for slice 4.

## Mathematical role

`FieldTrace.sepsSymbol eps k zeta = exp(-eps^2 <k,zeta>^2)` is **bounded by `1`**, so
`CylinderFourier.exists_unique_realizes_of_bound` and `boundedMultiplier` apply to it directly --
unlike to `Nonlinear.dtSymbol`, which is unbounded and for which only the `tsum_lintegral` form is
available. No differentiation appears anywhere in this module, which is why it is cheap where the
`D_t` seam is not.

## Downstream users

`Nonlinear.srcFourierVelocityMul_sepsSymbol_expand` and
`Nonlinear.sepsSymbol_mul_srcFourierVelocityMul` (`Gevrey/Nonlinear/VelocityExpansion.lean`), whose
`hSeps` argument this discharges. Item 69 (`prop:P08-decomp`) landed 2026-08-07 and is the
intended consumer; it takes `hSeps` as a hypothesis at **two** separate instances (Steps 1 and 3),
so the obligation this module leaves open is now doubled -- see `MATH-P08-decomp-nonvacuity`.

## Compatibility notes

Two things are easy to get wrong here and both are handled explicitly.

1. **The symbol must be the dilated one.** `CylinderFourier.Realizes` is stated in the *undilated*
   frequency and `sigma_eps` is source-normalized, so the `Realizes` instance is at
   `(k, zeta) |-> sigma_eps(k, 2 pi zeta)`, not at `sigma_eps`. Everything here routes through
   `srcRealizes_iff_realizes_dilate`, the disclosure lemma that exists to prevent that reading.
2. **`Realizes` is a.e.; `hSeps` is pointwise.** `coeFn_srcCoeff_eq_srcCoeffIntegral` moves the
   identity to `srcCoeffIntegral` only a.e. in the frequency. The upgrade to `forall zeta` is by
   continuity of both sides plus `Continuous.ae_eq_iff_eq`, which is why an integrability hypothesis
   appears on **both** fibres.

## Deferred tasks

<a id="MATH-P08-Seps-fibre-L1"></a>**`MATH-P08-Seps-fibre-L1`.**
`Integrable (fiberCoeff Psi k)` cannot be discharged here -- `Psi` is an `L^2` class produced by the
multiplier theorem and nothing forces its fibre into `L^1`. It is load-bearing rather than
decorative: `srcRealizes` gives the identity only a.e. in the frequency, and the upgrade to the
pointwise `forall zeta` that slice 4's `hSeps` demands is by continuity of both sides, which is what
the `L^1` fibre buys. Until a caller supplies it, `MATH-P08-Seps-witness` is closed only up to that
hypothesis. Nothing in this module bears on `thm:P08-main`, `prop:P08-decomp` or items
69-75, all of which remain unproved. Item 67 (`lem:P08-leibniz`) landed 2026-08-07 in
`Gevrey/Nonlinear/Decomposition.lean` without needing the fibre pair -- it mentions no `S_eps`. Item
68 (`lem:P08-L2`) landed the same day and still does not use the pair: it carries `hSeps` as a
hypothesis, so `MATH-P08-Seps-witness` is unchanged by it.
