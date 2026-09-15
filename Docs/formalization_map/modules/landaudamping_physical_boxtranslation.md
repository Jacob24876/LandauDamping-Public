---
module_path: LandauDamping/Physical/BoxTranslation.lean
import_path: LandauDamping.Physical.BoxTranslation
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - measure-theory
  - fourier
  - periodicity
  - physical-side
---

# The box: integrability, reflected translation, and the lattice character

## Main theorems

- `volume_sourceBox_ne_top`, `volume_periodicBox_ne_top`, `restrict_sourceBox_eq_restrict_periodicBox` —
  the two boxes have finite Lebesgue measure and restrict Lebesgue measure to the *same* measure,
  so every integral over `(0, 2π]^d` is literally the integral over `[0, 2π]^d`. The third is
  `AnalysisBase`'s `boxMeasure_eq_volume_restrict_periodicBox` with `boxMeasure` unfolded, named
  once so the conversion is a single rewrite.
- `integrable_restrict_of_continuous_periodic` — integrability on the box is **free** for
  continuous `2π`-periodic data: periodicity gives boundedness
  (`Limit.exists_norm_bound_of_continuous_periodic`) and a bounded measurable function on a finite
  measure space is integrable.
- `setIntegral_sourceBox_sub_eq_of_periodic` — **the one nontrivial measure-theoretic input**: for
  a continuous `2π`-periodic `f`, `∫_{Q_d} f (x − y) dy = ∫_{Q_d} f`. The map `y ↦ x − y` is
  measure preserving and carries the closed box onto the real-translated box, over which
  `AnalysisBase`'s `PeriodicBoxIntegral.realTranslatedBoxIntegral_eq_boxIntegral_of_periodic`
  returns the base box integral. This is what the substitution `w = x − y` in a torus convolution
  costs, and the only place a *reflected* translation is spent.
- `setIntegral_sourceBox_sub_shift_eq_of_periodic` — the pure-translation companion, which the
  Fubini step of `Limit.boxCoeff_torusConv` consumes.
- `mixedIntRealDot_add_twoPiShift`, `periodicX2pi_latticeChar`, `latticeChar_add_right`, `latticeChar_zero`, `latticeChar_mul_neg`, `latticeChar_neg_eq`
  — the lattice character's algebra: `2π`-periodicity, additivity in the **position** (`Limit.latticeChar_add`, in
  `PhysicalPDE/Modulation.lean`, is additivity in the *mode*), the zero mode as the constant `1`,
  the opposite mode as the pointwise inverse, and the identification of `latticeChar (−k)` with
  the conjugate exponential `e^{-i⟪k,·⟫}` that `Limit.boxCoeff` integrates against.
- `setIntegral_mul_latticeChar_neg` — where the two blocks meet: `Limit.boxCoeff` read backwards,
  as a raw box integral against that character, up to the factor `ν_d (2π)^d`.

## Mathematical role

Nothing here has convolution content; it is the box-and-character infrastructure the convolution
layer stands on. It was carried by `LandauDamping/Physical/Field.lean` until that file approached
the size cap, and is split out under `HYG-R10-physical-consolidation` item (4) — the seam that
entry itself named.

## Interval and regime

Every dimension `d`. No `hd : 1 ≤ d` is needed anywhere: at `d = 0` the box is a point of measure
`1` and every statement is a triviality that still holds. Hypotheses are uniformly `Continuous` +
`PeriodicBox.PeriodicX2pi`, which on the `2π`-cover is continuity on the torus. No decay,
smallness, Gevrey or `ε`-uniformity hypothesis appears.

## Downstream users

`LandauDamping/Physical/Field.lean` (the torus convolution, the defined field and the two bridges)
and, through it, the competitor's equation.

## Compatibility notes

- The file imports `AnalysisBase.Geometry.PeriodicBoxTranslation` directly; the two
  `setIntegral_sourceBox_sub_*` lemmas are this repository's first consumers of that layer, and
  they use it as it stands — no new `AnalysisBase` declaration was needed.
- `Limit.boxCoeff`'s integrand is spelled `Complex.exp (-(I * (∑ i, (k i : ℝ) * x i : ℝ)))` while
  `Limit.latticeChar` is `Complex.exp (I * (mixedIntRealDot k z : ℝ))`. `latticeChar_neg_eq` is
  the single lemma identifying `latticeChar (-k)` with the former; everything downstream reaches
  `boxCoeff` through it plus `setIntegral_mul_latticeChar_neg`. Do not re-derive the pairing
  inline.

## Deferred tasks

- No `sorry`, no `admit`, no custom `axiom`.
- **The character-algebra block belongs next to `Limit.latticeChar`.** `periodicX2pi_latticeChar`,
  `latticeChar_add_right`, `latticeChar_zero`, `latticeChar_mul_neg` and `latticeChar_neg_eq` are
  general facts with no box content, and `PhysicalPDE/Modulation.lean` is where `latticeChar_add`
  already lives. Moving them is mechanical and should happen the next time that file is edited;
  tracked by `HYG-R10-physical-consolidation`.
