---
module_path: LandauDamping/Base/GevreySymbol/GaussAbsorption.lean
import_path: LandauDamping.Base.GevreySymbol.GaussAbsorption
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
status: production
source: p11-density-source-easy-terms
alignment:
  - label: def:P11-Gamma
    declaration: GammaStar
    status: proved
  - label: def:P11-Gamma
    declaration: one_le_GammaStar
    status: proved
  - label: lem:P11-heat
    declaration: integral_thetaepsHeat_mul_gevrey_le
    status: proved
  - label: lem:P11-heat-moment
    declaration: integral_thetaepsHeat_mul_pow_gevrey_le
    status: proved
  - label: lem:P11-heat-moment
    declaration: integrable_gaussMomentIntegrand
    status: partial
    divergence: the finiteness clause `Gamma_*^{(j)} < infinity` of the same lemma, stated as
      integrability of the integrand rather than as a bound on its value; the source asserts
      finiteness without exhibiting a majorant, and the majorant used here is the explicit
      `gaussAbsorptionBound`, not the source's unnamed constant.
tags:
  - landau-damping
  - p11
  - gaussian
  - gevrey
  - absorption
  - supremum
  - promotion-candidate
---

# Gevrey-weighted heat-kernel absorption (P11 items 6, 7, 8)

## Main definitions
- `gevreyGaussProfile` — the profile `G_{r,μ,p}(w) = e^{μ⟨w⟩^p} ⟨w⟩^r e^{-‖w‖²/8}` whose supremum
  is `Γ_*`; the Gaussian rate `1/8` is what survives the kernel's own split once `ε ≤ 1` is used.
- `gaussAbsorptionBound` — the **explicit closed-form majorant**
  `B(r,μ,p) = e^μ · e^{Λ(μ,1/32,p/2)} · P(r/2,1/16)`, built from the two landed one-dimensional
  atoms `GevreyScalarInequalities.supGevrey` and `polyExpSupConst`. A bound, never claimed sharp.
- `GammaStar` — **`def:P11-Gamma` (`eq:P11-Gamma`)**, the absorption constant
  `Γ_*(r,μ,p) = 2^{n/2}·sup_w G_{r,μ,p}(w)`.
- `gaussMomentIntegrand` — the `ε = 1` integrand `(4π)^{-n/2}e^{-‖y‖²/4}‖y‖^j e^{μ⟨y⟩^p}⟨y⟩^r`.
- `GammaStarMoment` — **`Γ_*^{(j)}(r,μ,p)`**, its integral; the moment companion of `Γ_*`.

## Main theorems
- `jbr_rpow_eq` — `⟨x⟩^t = (1+‖x‖²)^{t/2}`, the form in which every `rpow` of the bracket is
  manipulated, so that `Real.sqrt` never enters the analysis.
- `jbr_smul_le` — `⟨εy⟩ ≤ ⟨y⟩` for `0 ≤ ε ≤ 1`; **one of the two places `ε ≤ 1` is spent**.
- `gevrey_weight_smul_le` — the Gevrey-weight leg of the substitution,
  `e^{μ⟨εy⟩^p}⟨εy⟩^r ≤ e^{μ⟨y⟩^p}⟨y⟩^r`.
- `gaussAbsorptionBound_pos` — `0 < B(r,μ,p)`, unconditionally.
- `gevrey_gauss_scalar_le` — the scalar core at `X = ‖w‖²`: `(1+X)^{p/2} ≤ 1 + X^{p/2}`, then the
  Gevrey atom, then the polynomial atom, each spending half of `e^{-X/8}`.
- `gevreyGaussProfile_le` — **item 6's boundedness statement**: the profile is bounded by `B`.
- `bddAbove_range_gevreyGaussProfile` — the `BddAbove` obligation, discharged **before** `Γ_*` is
  defined.
- `gevreyGaussProfile_le_GammaStar` — the only way the `⨆` in `Γ_*` is ever used:
  `G ≤ 2^{-n/2}Γ_*`.
- `one_le_GammaStar`, `GammaStar_pos` — `1 ≤ Γ_*` (the value at `w = 0` is `e^μ`), so `Γ_*` can be
  dropped into a product without a sign check.
- `GammaStar_mono_mu` — **`Γ_*` is nondecreasing in the Gevrey radius `μ`** (R11 Part A), the exact
  analogue of `FieldTrace.Csup_mono_mu` and for the same reason: the profile is pointwise
  nondecreasing in `μ` and the larger radius's supremum is still finite
  (`bddAbove_range_gevreyGaussProfile`), which is what `ciSup_mono` needs. Spent in one direction
  only — a datum estimate run at `lam' ≤ λ₁` has the smaller constant, so the landed conclusion
  survives verbatim.
- `continuous_jbr`, `continuous_jbr_rpow` — continuity of the bracket and of its real powers, over
  an **arbitrary** seminormed additive commutative group (the two landed lemmas of the same bare
  names, in `Echo/Defs.lean` and `Volterra/Resolvent/Weights.lean`, are the real-line instances;
  see the compatibility notes).
- `log_pi_bases` — private: the two logarithm decompositions `log(4π)` and `log(8π)` in terms of
  `log 2` and `log π`, which is what turns each `rpow` constant identity here into a linear
  identity `ring` can close.
- `gaussMomentIntegrand_nonneg`, `continuous_gaussMomentIntegrand`, `GammaStarMoment_def` — the
  structural facts about the moment integrand.
- `norm_pow_mul_gevreyGauss_le` — absorbing `j` powers of the norm costs `j` extra Sobolev orders:
  `‖y‖^j ≤ ⟨y⟩^j` and then item 6 at order `r + j`.
- `integrable_gaussMomentIntegrand` — `Γ_*^{(j)}` is finite in the regime `0 ≤ r`, `0 ≤ μ`,
  `0 < p < 2`.
- `integrable_thetaepsHeat_mul_gevrey` — integrability of `lem:P11-heat`'s integrand at the
  `ε`-scaled kernel; the **second** place `ε ≤ 1` is spent.
- `integral_thetaepsHeat_mul_pow_gevrey_le` — **`lem:P11-heat-moment` (`eq:P11-heat-moment`)**:
  `∫ Θ_ε ‖w‖^j e^{μ⟨w⟩^p}⟨w⟩^r ≤ ε^j Γ_*^{(j)}`. The only source of `ε`-smallness in the packet.
- `GammaStarMoment_zero_le_GammaStar` — `Γ_*^{(0)} ≤ Γ_*`, the identification of the `2^{n/2}` in
  `def:P11-Gamma` with `∫(4π)^{-n/2}e^{-‖y‖²/8}`.
- `integral_thetaepsHeat_mul_gevrey_le` — **`lem:P11-heat` (`eq:P11-heat`)**:
  `∫ Θ_ε e^{μ⟨w⟩^p}⟨w⟩^r ≤ Γ_*(r,μ,p)`, `ε`-uniformly. Derived from the moment lemma at `j = 0`,
  as `rem:P11-heat-moment` requires.

## Mathematical role
Smearing against `Θ_ε` costs a constant, uniformly in `ε ∈ (0,1]`, even against a
Gevrey-exponential and a polynomial weight; and each power of the smearing variable buys a factor
`ε`. This is what makes `C_in` and `C_nl` `ε`-uniform, and `C5` of the source is explicit that the
constant is `2^{r/2}Γ_*` and **not** `1`.

`p < 2` is what makes the profile bounded at all — at `p = 2` the Gevrey gain is not beaten by the
Gaussian — and it enters through `exp_gevrey_mul_exp_neg_le`, whose `s < 1` becomes `p/2 < 1`.
`ε ≤ 1` is spent exactly twice and is deliberately not a global convention (`rem:P11-eps-le-1`).

## Compatibility notes
**`continuous_jbr` and `continuous_jbr_rpow` are allowlisted duplicates.** Both are generalizations
of a landed real-line lemma -- `LandauDamping.Echo.continuous_jbr` and
`Volterra.Resolvent.continuous_jbr_rpow` -- to an arbitrary seminormed additive commutative group,
which is what the moment integrand needs since its variable is `EuclideanSpace ℝ (Fin n)` and not
`ℝ`. Lean accepts all three (distinct namespaces); the index keys on the bare name, so the two
appear in `Docs/formalization_map/duplicate_declarations.txt` with their reason. Register entry
`HYG-P11-jbr-continuity` records that the merge belongs to the `PROM-P11-symbol` move, at which
point the two real-line copies should be deleted in favour of these.

`Γ_*` is a real supremum, and Mathlib's `⨆` returns the junk value `0` on an unbounded set. The
file therefore states the explicit majorant and its `BddAbove` corollary *before* `Γ_*` is defined,
and exposes only `gevreyGaussProfile_le_GammaStar` and `one_le_GammaStar` as its API — the trap
`MATH-P09-closure`'s `bddE` field records.

Split off from `HeatKernel.lean`, where the blueprint scheduled items 6-8, for a structural
reason: slice 3 makes `Base/FieldTrace/Defs.lean` import `HeatKernel.lean`, so that file must be
free of everything downstream of `Defs.lean`, whereas this file reuses
`FieldTrace.integrable_gaussian_normSq` from `FiberSobolev/SymbolBound.lean` and imports
`LandauDamping.Parameters` for `jbr`.

## Downstream users
`LandauDamping/Gevrey/Density/Initial.lean` (item 12); items 14, 22, 23, 27 of the P11 blueprint,
which are not yet landed.

## Deferred tasks
`PROM-P11-symbol`. The reuse of `FieldTrace.integrable_gaussian_normSq` couples this file to
`FiberSobolev/SymbolBound.lean`, which `DEC-6` defers as one promotion batch — so this file should
be merged into that batch rather than promoted independently.

## R11 Part A -- `GammaStar` is monotone in the Gevrey radius (2026-09-11)

`GammaStar_mono_mu` is the exact analogue of `FieldTrace.Csup_mono_mu`: the profile `G_{r,mu,p}`
is pointwise nondecreasing in `mu`, and the larger radius's supremum is still finite
(`bddAbove_range_gevreyGaussProfile`), which is what `ciSup_mono` needs. R11 Part A spends it in
one direction only -- the datum's estimates run at a radius `lam' <= lambda_1`, so their constant
is **smaller** than the landed `lambda_1` one and the landed conclusion survives verbatim.
