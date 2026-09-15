---
module_path: LandauDamping/Limit/EquilibriumBridge/PhysicalDatum.lean
import_path: LandauDamping.Limit.EquilibriumBridge.PhysicalDatum
namespace: LandauDamping.Limit
dependency_layer: HarmonicAnalysis
status: production
source: cleanld
tags:
  - equilibrium
  - velocity-moments
  - inhabitation
---

# `Limit.AnalyticMomentDatum` is inhabited — the Gaussian equilibrium

## Main definitions

None: every declaration is a theorem about the landed `Limit.gaussianMomentFamily`.

## Main theorems

- `iteratedCoordDerivX_const_mul_complex` — a **complex** constant passes through the multi-index coordinate derivative. The landed `FieldTrace.iteratedCoordDerivX_const_smul` carries a real scalar only; multiplication by `c : C` is the continuous `R`-linear map `c . id`, so `FieldTrace.iteratedCoordDerivX_clm` gives this at once.
- `s3RegX_zero_fun` — the zero function is in the `S3` bundle at every order. This is the `k != 0` branch of `hreg`: a spatially homogeneous family has nothing at a nonzero spatial mode.
- `gaussianMomentFamily_comp_xToEuclidean`, `gaussianMomentFamily_zero_comp` — the family pulled back to the chart is *one complex constant* times a Gaussian derivative, with the mode cutoff absorbed into that constant. Writing it as a single complex factor rather than a real scalar times a complex one is what lets `iteratedCoordDerivX_const_mul_complex` be applied once, with no case split.
- `gaussianMomentFamily_of_ne` — spatial homogeneity: every nonzero spatial mode vanishes.
- `I_pow_mul_negI_pow` — `i^m (-i)^{m+n} = (-i)^n`, the only algebra the naming equation needs.
- `iteratedCoordDerivX_gaussianMomentFamily` — **`AnalyticMomentDatum.hvel` for the Gaussian family, at both levels**: `d^alpha (f0 beta)_k = i^{|alpha|}(f0 (alpha+beta))_k`. The `beta = 0` level is the landed `Limit.isVelocityMomentFamily_gaussian`; the general level is new here and is what the datum's `hvelShift` — hence the gradient leg of `hG0bd` — consumes.
- `norm_iteratedCoordDerivX_weight_mul_gauss_le` — the pointwise Leibniz bound behind `hreg`: every derivative of `Psi . f0` is dominated by a finite sum of `e^{lam0<zeta>} ||d^mu f0hat(zeta)||`, the weight-derivative factor coming from the landed `CylinderFourier.norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le`, which bounds `d^delta Psi` by `Psi` itself.
- `s3RegX_weight_mul_gaussianMomentFamily` — **`AnalyticMomentDatum.hreg` for the Gaussian family**, the field the R3 packet left open. `|beta| <= 1` is *not* a hypothesis: the bundle holds at every multi-index, every mode, every Sobolev order `q` and every radius `0 <= lam0`.
- `integrable_analyticWeight_sq_gaussianMomentFamily` — `AnalyticMomentDatum.hL2`: transport to the chart along `FieldTrace.xToEuclidean_measurePreserving`, then dominate `e^{lam0||xi||}` by `e^{lam0<xi>}` (`norm_le_jbr`) and apply the `n = 2` Gaussian tail estimate at radius `2 lam0`.
- `analyticMomentDatum_gaussian` — **the witness**: all four fields of `Limit.AnalyticMomentDatum` at the Gaussian equilibrium `f0hat(eta) = e^{-||eta||^2/2}`, for every Sobolev order `q` and every radius `0 <= lam0`.
- `gaussianMomentFamily_zero_zero_ne_zero` — **the nondegeneracy**: the witness's zeroth moment at the zero mode is the Gaussian, not the zero function.
- `exists_nondegenerate_analyticMomentDatum` — the two together, as one existential: there is a velocity-moment family satisfying cleanLD's `f0` hypothesis bundle whose zeroth moment is nonzero.

## Mathematical role

`Limit.equilibriumClass_of_analyticMomentDatum` (`Limit/EquilibriumBridge.lean`) is conditional on
`Limit.AnalyticMomentDatum`, and before this module nothing in the repository showed that bundle to
be satisfiable. **That is a vacuity risk, not merely an incompleteness**, and this repository has
been bitten by one before: `Limit/AdmissibleWitness.lean`'s own docstring records that both
admissibility classes are satisfied by the all-zero datum, so a class without a *nondegenerate*
inhabitation theorem closes nothing. This module supplies the nondegenerate witness.

### What each field cost

`hvel` and `hhom` are bookkeeping: `gaussianMomentFamily` is *defined* as
`1_{k=0}(-i)^{|beta|} d^beta f0hat`, so both levels of the naming equation are the additivity
`d^alpha(d^beta f0hat) = d^{alpha+beta} f0hat` together with `i^{|alpha|}(-i)^{|alpha|} = 1`.

`hreg` is the only analytic content, and it is the field the R3 blueprint did not commission. The
route is Leibniz (`CoordSobolev.norm_iteratedCoordDerivX_mul_le`) against the landed
weight-derivative bound, reducing every derivative of the weighted product to a finite sum of
`e^{lam0<zeta>}||d^mu f0hat||`, each of which `EquilibriumBridge/GaussianTails.lean` puts in
`L^1 cap L^2`. Both conjuncts of `S3RegX` are then domination arguments (`Integrable.mono'`,
`MemLp.mono'`) against that sum.

### One measured obstacle worth recording

`CoordSobolev.norm_iteratedCoordDerivX_mul_le` is stated at a general normed ring, and at `A = C`
the norm instance reached through `NormedRing`/`NormedAlgebra` is defeq to but not syntactically
equal to `Complex.instNorm` — so `rw` cannot see the pattern while `exact` can. Its own docstring
records this for the `leibniz_..._complex` restatement; the consequence here is that every step of
`norm_iteratedCoordDerivX_weight_mul_gauss_le` after the Leibniz application is a `calc` closed by
`exact`/`gcongr` rather than a rewrite of the goal.

## Downstream users

None yet. The witness is a fidelity statement about `Limit.AnalyticMomentDatum`, so its consumers
are the register and the two R3 module pages rather than a later estimate.

## Compatibility notes

No time variable, no `eps`, no `LDParameters`. Every dimension `d` including `d = 0`, every `q`,
every radius `0 <= lam0`, every mode. **No radius is spent and no smallness is assumed.**

## Deferred tasks

- **What the witness does not claim, and where that is finished.** It does not show
  `Limit.physicalMomentSum (q+1) lam0` of the Gaussian family is below `Limit.bridgeDelta0` — that
  is cleanLD's own smallness hypothesis on `f0`, carried by the constructor, and it is a statement
  about a *scaled* equilibrium. So this module shows the hypothesis bundle satisfiable field by
  field; the *conjunction* with `hmom`/`hdelta0` is `EquilibriumBridge/SmallGaussian.lean`'s
  `Limit.nonempty_equilibriumClass_nondegenerate`, which scales this family by
  `bridgeDelta0 / (1 + physicalMomentSum ...)`. Both are recorded on register entry
  `MATH-MAIN-equilibrium-public-bridge`, findings (v)–(vii).
- No `alignment:` rows: this module formalizes no labelled source statement. It is an inhabitation
  witness, in the convention `Limit.unregProfileSolution_of_zeroMode` (`Limit/Profile/Unreg.lean`)
  and `Limit.equilibriumClass_gaussian` (`Limit/AdmissibleWitness.lean`) already use — the source
  label for what the witness *unblocks* stays on
  `landaudamping_limit_equilibriumbridge.md`'s `thm:MV` row.
- `iteratedCoordDerivX_const_mul_complex` and `s3RegX_zero_fun` mention no Landau-damping object
  and belong beside `FieldTrace.iteratedCoordDerivX_const_smul`
  (`Base/FieldTrace/PullbackField/ChainRule.lean`) and `FieldTrace.S3RegX` respectively; both are
  recorded on `PROM-R3-equilibrium-bridge-general` and kept in the paper layer for now, on the
  reason that entry already gives.
