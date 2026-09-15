---
module_path: LandauDamping/Physical/VelocityIntegral.lean
import_path: LandauDamping.Physical.VelocityIntegral
namespace: LandauDamping.Limit
dependency_layer: FunctionSpaces
status: production
source: cleanld
tags:
  - fourier-analysis
  - velocity-moments
  - free-transport
  - uniqueness
  - physical-side
---

# The velocity integral of a sheared profile, read off the characteristic line

## Main definitions

- `boxChar` — the analysis character `e^{−i⟪k,x⟫}` that `Limit.boxCoeff` integrates against, spelled
  exactly as it appears inside `boxCoeff`; the conjugate of `Limit.latticeChar`.

## Main theorems

- `boxChar_def`, `boxCoeff_eq_boxMeasure_integral` — the character's defining identity, and
  `boxCoeff` re-spelled (definitionally) as a box-measure integral against it.
- `norm_boxChar`, `continuous_boxChar` — the character is unimodular and continuous.
- `periodicX2pi_boxChar` — the analysis character is `2π`-periodic; the lattice shift contributes
  `e^{−2πin} = 1`.
- `boxChar_sub_smul` — **the character factorization on the characteristic line**: shifting the
  position by the free-transport displacement `t·v` multiplies the character by the velocity
  character at the trace frequency `t·k`. Derived from `Limit.fourierMode_sub_smul` by cancelling
  `fourierMode`'s normalization and conjugating; the character algebra is not redone.
- `integrable_boxMeasure_of_continuous`, `integrable_periodicBox_of_continuous` — every continuous
  function is integrable on the position box, in the two box spellings.
- `integral_boxMeasure_norm_sub` — translation invariance of the box integral of the **modulus** of
  a continuous `2π`-periodic function. This is what makes the sheared Fubini hypothesis derivable
  from the unsheared one.
- `integral_boxMeasure_shear_mul_boxChar` — the translation step fibre by fibre:
  `∫_Q g(x − t·v, v) e^{−i⟪k,x⟫} dx = e^{−i⟪t·k,v⟫} ∫_Q g(y,v) e^{−i⟪k,y⟫} dy`.
- `boxCoeff_velocityIntegral` — **the zeroth velocity frequency of the analysis map is the velocity
  integral**, unconditionally: the two sides are the same Bochner integral, so the identity holds at
  the junk value too and no integrability hypothesis is needed.
- `boxCoeff_velocityIntegral_shear` — **blueprint item 19.15, the characteristic-line identity**:
  `boxCoeff (x ↦ ∫ g(x − t·v, v) dv) k = physCoeff g k (t·k)`.

## Mathematical role

The uniqueness argument needs the density of a free-transport-sheared profile,
`ρ(t,x) = ∫_{ℝ^d} g(x − t·v, v) dv`, expressed through the profile's own coefficient field. The
answer is that its box coefficients are exactly `physCoeff g k` evaluated on the **characteristic
line** `η = t·k` — which is the analysis-side twin of
`Limit.HasMixedGevreyDecay.integral_pullbackReconstruction`, and what supplies blueprint item
19.14's `hrho`.

The mechanism is three moves. Fubini takes the `x`-integral inside; there the integrand is
`2π`-periodic, so the box integral is translation invariant (`AnalysisBase`'s
`PeriodicBoxIntegral.periodicBoxIntegral_sub_realShift_eq`) and the substitution `y = x − t·v`
factors the character by `boxChar_sub_smul`; Fubini then takes the `v`-integral back inside, where
it is the velocity transform at `η = t·k`.

**The sheared product integrability is derived, not assumed.** The first Fubini step needs
`(x,v) ↦ g(x − t·v, v)·e^{−i⟪k,x⟫}` integrable on `Q_d × ℝ^d`, which is *not* an instance of
`integrable_physMoment_of_memPhysHkEll` — the shear does not preserve the box measure. It is
obtained from `integrable_prod_iff'`: each `x`-fibre is continuous on a compact box, and the fibre
integral of the modulus is unchanged by the shear (`integral_boxMeasure_norm_sub`), so the
`v`-marginal is the unsheared one. In particular **no shear-invariance statement for
`MemPhysHkEll` (blueprint item 19.16) is used here**, and this module does not depend on it.

## Interval and regime

Every dimension `d`, every time `t : ℝ` (no horizon, no sign condition), every mode `k`.
`boxCoeff_velocityIntegral` is unconditional in `u`. `boxCoeff_velocityIntegral_shear` asks that `g`
be `2π`-periodic in position (`PeriodicBox.PeriodicX2pi` fibrewise) and lie in `MemPhysHkEll K L`
with `d < 2L`; the latter is exactly what
`Limit.integrable_physMoment_of_memPhysHkEll` needs at `β = 0`. The character lemmas are
unconditional in `d`, `k`, `x`, `v` and `t`.

## Downstream users

Blueprint item 19.14 (`LandauDamping/Physical/Field.lean`) consumes
`boxCoeff_velocityIntegral_shear` as its `hrho`; item 19.22's density clause spends it again at each
time of the horizon.

## Compatibility notes

- **Why the analysis character is declared here.** `boxChar k = e^{−i⟪k,·⟫}` is the conjugate of
  `Limit.latticeChar`, whose `2π`-periodicity is proved in `LandauDamping/Physical/Field.lean`
  (`periodicX2pi_latticeChar`, blueprint item 19.13). That file sits **downstream** of this one —
  item 19.14 consumes item 19.15's conclusion — so importing it here would create an import cycle.
  The periodicity of the conjugate character is therefore proved locally, once, and
  `boxChar_sub_smul` is derived from the landed `Limit.fourierMode_sub_smul` rather than by redoing
  the character algebra.
- `boxCoeff_eq_boxMeasure_integral` is `rfl`: `boxCoeff`'s `∫ x in sourceBox d, …` *is*
  `∫ x ∂(boxMeasure d)`, and the two box spellings agree as measures by `AnalysisBase`'s
  `boxMeasure_eq_volume_restrict_periodicBox` (the half-open `(0,2π]^d` and the closed `[0,2π]^d`
  differ by a null set). That certificate is what lets the `AnalysisBase` translation lemma, which
  is stated over the **closed** box, be applied to integrals written over the source box.
- `integral_boxMeasure_norm_sub` routes the real-valued statement through the complex-valued
  `periodicBoxIntegral_sub_realShift_eq` (which is `ℂ`-specific) by applying it to
  `x ↦ (‖f x‖ : ℂ)` and using `integral_ofReal`. No second, real-valued translation lemma is
  declared.

## Deferred tasks

- **A duplicate that must be consolidated once both files land.**
  `LandauDamping/Physical/Multiplier.lean` (a sibling of this module, neither importing nor
  imported by it, and already wired into `All.lean`) declares
  `LandauDamping.Limit.norm_exp_neg_I_mul_ofReal` — `‖e^{−i r}‖ = 1` for real `r`, with the same
  two-line proof this module needs twice. Declaring it here as well would be a *duplicate
  declaration* the moment both reach `All.lean`, so this module writes the computation out inline
  in `norm_boxChar` and in the product-integrability step of
  `boxCoeff_velocityIntegral_shear` instead. The consolidation is to move that lemma up into
  `LandauDamping/Physical/Analysis.lean`, which both modules import, and delete both copies; it is
  deliberately left to the packet close because `Physical/Analysis.lean` is outside this item's
  edit scope.
- Otherwise none: the two headline statements landed with exactly the blueprint's conclusions, and
  no hypothesis beyond the blueprint's list was needed. These are helpers with no source `label:`,
  so no `alignment:` row is affected.
