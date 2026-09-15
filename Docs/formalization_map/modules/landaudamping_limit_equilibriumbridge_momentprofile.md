---
module_path: LandauDamping/Limit/EquilibriumBridge/MomentProfile.lean
import_path: LandauDamping.Limit.EquilibriumBridge.MomentProfile
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - velocity-moments
  - schwartz
---

# `Limit.AnalyticMomentDatum` from an arbitrary smooth velocity profile

## Main definitions

- `momentFamilyOfProfile` — the velocity-moment family of a velocity profile `G : X d -> C`:
  `f0 alpha k := 1_{k=0} (-i)^{|alpha|} d^alpha G`. Downstream `G` is `Fourier f0` for a Schwartz
  physical `f0`; here it is arbitrary. The mode cutoff is a **real** scalar, which is what keeps
  every derivative computation free of a case split.
- `AnalyticProfileL2 M lam G` — cleanLD's displayed finiteness, on the chart: every coordinate
  derivative of `G` up to order `M`, weighted by `e^{lam ||.||}`, is square-integrable. Not an
  addition to cleanLD: its displayed bound *asserts* these `L2` norms are finite.

## Main theorems

- `gaussianMomentFamily_eq_momentFamilyOfProfile` — the landed Gaussian family of
  `Limit/AdmissibleWitness.lean` **is** this construction at the Gaussian profile, definitionally,
  so the two developments cannot drift.
- `momentFamilyOfProfile_comp_xToEuclidean`, `momentFamilyOfProfile_zero_comp` — the family on the
  chart, and the zero-mode fibre with the cutoff evaluated.
- `momentFamilyOfProfile_of_ne` — `AnalyticMomentDatum.hhom`, spatial homogeneity, by construction.
- `iteratedCoordDerivX_momentFamilyOfProfile` — `AnalyticMomentDatum.hvel` at both levels,
  `d^alpha (f0 beta)_k = i^{|alpha|}(f0 (alpha+beta))_k`. Only `C^infty` of the profile is used:
  multi-index additivity (`CoordSobolev.iteratedCoordDerivX_add`) and
  `i^{|alpha|}(-i)^{|alpha|} = 1`. **No decay, no radius.**
- `integrable_expNegMulJbr_chart` — `e^{-c<zeta>}` is integrable on the chart for `0 < c`, the
  landed `Background.integrable_exp_neg_mul_jbr` transported along the measure-preserving
  re-norming. **The only place the radius margin is spent.**
- `memLp_expMulJbr_mul_profileDeriv` — the `L2` leg of `hreg`'s input, at **no** radius cost:
  `e^{lam<zeta>} <= e^{lam} e^{lam0 ||zeta||}` for `0 <= lam <= lam0`.
- `integrable_expMulJbr_mul_profileDeriv` — the `L1` leg, by Cauchy-Schwarz
  (`MemLp.integrable_mul`) against `e^{lam<zeta> - lam0||zeta||} <= e^{lam0} e^{-(lam0-lam)<zeta>}`.
  **This is where `lam < lam0` is required**, and necessarily so (below).
- `sum_sub_add_le` — the order bookkeeping: a Leibniz term `d^{gamma-delta+beta}` at `|gamma| <= q`
  and `|beta| <= 1` sits at order `<= q+1`, which is exactly cleanLD's `M_0`.
- `norm_iteratedCoordDerivX_weight_mul_profile_le` — the pointwise Leibniz bound behind `hreg`,
  against the landed weight-derivative bound
  `CylinderFourier.norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le`.
- `s3RegX_weight_mul_momentFamilyOfProfile` — `AnalyticMomentDatum.hreg`.
- `integrable_analyticWeight_sq_momentFamilyOfProfile` — `AnalyticMomentDatum.hL2`, transported to
  `EuclideanSpace`.
- `analyticMomentDatum_of_profile` — **the deliverable**: all four fields of
  `Limit.AnalyticMomentDatum q lam (momentFamilyOfProfile G)`, for every `q`, from `C^infty` of `G`
  and `AnalyticProfileL2 (q+1) lam0 G` at any `lam0 > lam >= 0`.

## Mathematical role

`EquilibriumBridge/PhysicalDatum.lean` builds the datum at one concrete profile, the Gaussian. This
module keeps that file's *structure* and drops its *function*, so that
`EquilibriumBridge/SchwartzDatum.lean` can instantiate it at `Fourier f0` for an arbitrary
Schwartz-class physical equilibrium — which is what closes `thm:MV`'s quantifier.

### The one radius margin, and why it is not avoidable

`hreg` asks for `e^{lam<zeta>} ||d^mu G||` in **`L^1 cap L^2`** for `|mu| <= q+1`, while cleanLD's
displayed hypothesis gives only `L^2` at radius `lam0`. The `L^2` half transfers at `lam = lam0`;
the `L^1` half does not, and no amount of Schwartz decay repairs it. Counterexample, with
`F(eta) = e^{-lam0<eta>}<eta>^{-(d+1)/2}`:

- `F` is Schwartz (it and all its derivatives decay exponentially);
- `e^{lam0 ||eta||} d^alpha F` is in `L^2` at **every** order `alpha`, since each such function is
  `O(<eta>^{-(d+1)/2})` and `d+1 > d`;
- `e^{lam0<eta>} F = <eta>^{-(d+1)/2}` is **not** in `L^1` for `d >= 1`, since `(d+1)/2 <= d`.

So the strict inequality `lam < lam0` is necessary, not an artefact of the proof route. At
`lam < lam0` it is immediate: `e^{-(lam0-lam)<zeta>}` is square-integrable, and Cauchy-Schwarz
against cleanLD's own `L^2` function finishes.

## Downstream users

- `LandauDamping/Limit/EquilibriumBridge/SchwartzDatum.lean` — instantiates the profile at
  `Fourier f0` for Schwartz `f0`, giving `Limit.analyticMomentDatum_of_schwartz` and the retyped
  bridge `Limit.equilibriumClass_of_schwartz`.

## Compatibility notes

No time variable, no `eps`, no `LDParameters`. Every dimension `d` including `d = 0`, every
`q : Nat`, every mode, every pair `0 <= lam < lam0`. Global on `X d`.

## Deferred tasks

- No `alignment:` rows: this module formalizes no labelled source statement. It is the
  profile-independent skeleton whose Schwartz instance carries `thm:MV`'s row, on
  `landaudamping_limit_equilibriumbridge_schwartzdatum.md`.
- The radius margin is recorded as register entry `MATH-R3-hreg-radius-margin` (status `standing`:
  the counterexample above shows it cannot be removed, so it is a permanent design fact rather
  than a postponement).
- `integrable_expNegMulJbr_chart` mentions no Landau-damping object beyond the base carrier: it is
  the transport of `Background.integrable_exp_neg_mul_jbr` along
  `FieldTrace.xToEuclidean_measurePreserving`, and belongs beside that lemma. Recorded on
  `PROM-R3-equilibrium-bridge-general` and kept in the paper layer for now, on the reason that
  entry gives.
