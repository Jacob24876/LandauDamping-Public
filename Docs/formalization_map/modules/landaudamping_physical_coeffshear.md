---
module_path: LandauDamping/Physical/CoeffShear.lean
import_path: LandauDamping.Physical.CoeffShear
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - fourier-analysis
  - free-transport
  - shear
  - uniqueness
  - physical-side
---

# The shear product, on the analysis side

## Main definitions

- `mixedChar` — the joint analysis character `e^{−i⟪k,z⟫}·e^{−i⟪η,v⟫}` of `Limit.physCoeff`, as one
  function on `Q_d × ℝ^d`.

## Main theorems

- `mixedChar_def`, `norm_mixedChar`, `continuous_mixedChar`, `integrable_mul_mixedChar` — the
  character's defining identity, unimodularity, continuity, and the fact that multiplying by it
  preserves joint integrability.
- `physCoeff_eq_prodIntegral` — **the representation the whole module runs on**: `Limit.physCoeff`
  as a *single* integral against `mixedChar` on `Limit.physProdMeasure d`, rather than the nested
  pair its definition carries. Every interchange below is then one application of a Fubini or
  dominated-convergence lemma instead of two.
- `latticeChar_add_smul` — the character factorization along the characteristic line,
  `latticeChar l (z + t·v) = latticeChar l z · e^{i⟪t·l,v⟫}`; `Limit.boxChar_sub_smul` with the
  frequency conjugated.
- `continuous_latticeCharShear`, `integrable_latticeCharShear_mul`, `continuous_tsum_latticeCharShear`, `integrable_tsum_latticeCharShear_mul`
  — the side conditions, all of them consequences of unimodularity: the sheared character and an
  `ℓ¹` superposition of such characters are continuous and bounded, so multiplying by either
  preserves joint integrability.
- `physCoeff_shear` — **shear covariance**: the free-transport shear acts on the analysis map by a
  translation of the velocity frequency, `physCoeff (w(· + t·)) k η = physCoeff w k (η − t·k)`.
  This is what replaces an integration by parts in *position* downstream: the bracket
  `𝒟ₜ = ∂_v − t∂_z` is `∂_v` read through the profile change of variables, so transporting to the
  unsheared variables first leaves only the velocity multiplier, whose hypotheses are fibrewise in
  position. The engine is `Limit.integral_boxMeasure_shear_mul_boxChar` read at `−t`, with the two
  Fubini swaps `MeasureTheory.integral_prod_symm`.
- `physCoeff_latticeCharShear` — **the modulation identity, and it carries no hypothesis at all**:
  `physCoeff (latticeChar l (· + t·) · u) k η = physCoeff u (k − l) (η − t·l)`. Both steps are
  pointwise rewritings of an integrand followed by `integral_const_mul`, so the identity holds at
  the Bochner integral's junk value too.
- `physCoeff_tsum_latticeCharShear_mul` — the same for an `ℓ¹` superposition of modes. This is the
  one genuine interchange of the module (`integral_tsum_of_summable_integral_norm`).
- `physCoeff_physicalField_mul` — the competitor's field `Limit.physicalField W b t`, evaluated on
  the characteristic and multiplied against one factor.
- `physCoeff_physicalField_shearDot` — **the headline**: the same against a `Fin d`-indexed family
  *is* `Limit.shearDot t (bareFieldCoeff W b t) (fun j => physCoeff (U j))`.

## Mathematical role

The uniqueness argument needs the analysis-direction twin of the landed synthesis identity
`Limit.profileReconstruction_shearDot`, and cannot reuse it: that theorem hypothesises mixed
**Gevrey** decay of the coefficient field, and a competitor in a finite-Sobolev class `H^K_L` has
none. This module supplies the twin under polynomial hypotheses — in fact under no decay hypothesis
at all, only `ℓ¹` field coefficients and joint integrability of the profile.

The mathematical content is one line: the character of the free-transport pullback factorizes as
`latticeChar l (z + t·v) = latticeChar l z · e^{i t⟪l,v⟫}`, so multiplying a profile by it shifts
the position mode by `l` and the velocity frequency by `t·l` — which is exactly the shift
`Limit.shearDot` performs. Everything else in the file is the bookkeeping that lets that line be
applied under an integral and summed over the lattice.

**Why `physCoeff_eq_prodIntegral` comes first.** `Limit.physCoeff` is defined as the position
analysis map applied to the velocity transform, i.e. with two nested integrals. Interchanging a
lattice sum with a *nested* pair of integrals means dominating twice; against the single product
integral it is one application of `integral_tsum_of_summable_integral_norm`. The price is one
Fubini, paid once, at the top of the file.

## Interval and regime

Every dimension `d`, every `t : ℝ` with no sign condition, every mode `k` and velocity frequency
`η`. The modulation identity is unconditional. The superposition lemmas ask absolute summability of
the mode coefficients — supplied downstream by `Limit.summable_norm_bareFieldCoeff` from the
source's own kernel decay — and joint integrability of the profile on `Q_d × ℝ^d`, supplied by
`Limit.integrable_physMoment_of_memPhysHkEll`. No decay, smallness, Gevrey or `ε`-uniformity
hypothesis appears anywhere in the file.

## Downstream users

Layer D of `_formalization/r10_physical_uniqueness.blueprint.md` (blueprint items 19.26–19.28 and
19.30): the competitor's velocity-moment coefficients satisfy `eq:unreg-profile`, whose two
right-hand summands are both `Limit.shearDot`s of `Limit.bareFieldCoeff` against a family, and
`physCoeff_physicalField_shearDot` is the step that produces them.

## Compatibility notes

- `Limit.physicalField W b t x j` is *by definition* `∑' k, bareFieldCoeff W b t k j · latticeChar k x`,
  so `physCoeff_physicalField_mul` is `physCoeff_tsum_latticeCharShear_mul` read at
  `c = fun l => bareFieldCoeff W b t l j` and nothing more. Do not re-derive the series form.
- `integral_congr_ae` applied to a bare `∀ p, …` produces a higher-order unification problem that
  `rw` cannot then use (the resulting pattern is `?f i a.1 a.2`). Every use in this file is inside
  a **typed** `have`, which pins the two functions; the same applies to `integral_finset_sum`.
- `MeasureTheory.integral_const_mul` and `integral_mul_const` are applied as terms with explicit
  arguments rather than by `rw`: the ambient `open` brings `intervalIntegral`'s homonyms into
  scope, and the rewrite then reports a missing pattern that is visibly present.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- Not a promotion candidate in its present form: `Limit.physCoeff`, `Limit.latticeChar` and
  `Limit.physicalField` are all LandauDamping-side objects carrying this repository's own
  normalizations. The product-integral representation `physCoeff_eq_prodIntegral` would generalize,
  but it is two lines over `AnalysisBase`'s existing Fubini once `physCoeff` is.
