---
module_path: LandauDamping/Limit/AdmissibleWitness.lean
import_path: LandauDamping.Limit.AdmissibleWitness
namespace: LandauDamping
dependency_layer: HarmonicAnalysis
status: production
tags:
  - landau-damping
  - p19
  - admissibility
  - inhabitation
  - equilibrium
  - gaussian
---

# `LandauDamping/Limit/AdmissibleWitness.lean`

Both admissibility classes are inhabited — degenerately, and nondegenerately. No source label:
inhabitation. The labelled statements the classes bundle are on
`landaudamping_limit_admissible.md`.

## Main definitions

- `zeroModeIndicator` — the mode cutoff of a spatially homogeneous equilibrium, as a **real scalar**
  rather than an `if` on `C`.
- `witnessGaussianX` — the Gaussian velocity profile pulled back to the `X d` chart.
- `gaussianMomentFamily` — the velocity-moment family `ass:P07-f0`'s naming identity **forces** for
  a given zeroth moment: `f0 alpha k := 1_{k=0} . (-i)^{|alpha|} . d^alpha f0hat`.
- `gaussianGrad` — the Fréchet derivative of `e^{-||eta||^2/2}` as a real-linear functional into `C`,
  `zeta |-> -e^{-||zeta||^2/2}<zeta, .>`.
- `gaussianG0` — the explicit Gevrey/moment budget `3 e^{lambda_1} e^{(lambda_1+2)^2/2}`.
- `equilibriumClass_zero` — the all-zero equilibrium as a term of `Limit.EquilibriumClass` (a `def`,
  because the class carries data).

## Main theorems

- `isVelocityMomentFamily_zero` — the all-zero moment family satisfies the naming identity.
- `initialClass_zero` — `Limit.InitialClass` at the all-zero datum.
- `initialClassAt_zero` — the same at **every** admissible datum radius: `Limit.InitialClassAt P lam'` at the all-zero datum for each `lam'` in the class's own window `lam P 0 <= lam' <= lambda_1` (R11 Part A). `initialClass_zero` is its `lam' = lambda_1` case.
- `zeroModeIndicator_zero`, `zeroModeIndicator_of_ne` — the cutoff's two values.
- `gaussianMomentFamily_apply`, `gaussianMomentFamily_zero_zero` — the family's unfolding, and that
  its zeroth moment at the zero mode **is** `Volterra.Resolvent.witnessGaussian d`.
- `contDiff_witnessGaussian`, `contDiff_witnessGaussianX` — smoothness of the profile, on the
  velocity fibre and in the `X d` chart.
- `isVelocityMomentFamily_gaussian` — **`ass:P07-f0`'s naming identity for the Gaussian family**.
- `hasFDerivAt_witnessGaussian` — `gaussianGrad` is the derivative.
- `norm_witnessGaussian`, `norm_gaussianGrad_le` — `||f0hat|| = e^{-r^2/2}` exactly, and
  `||grad f0hat|| <= e^{-r^2/2} r` by Cauchy-Schwarz.
- `poly_le_three_exp` — `1 + r + r^2 <= 3 e^{2r}` for `r >= 0`, three applications of
  `Real.add_one_le_exp`.
- `gaussian_hG0bd` — **the Gevrey/moment budget**, uniformly in `zeta`.
- `equilibriumClass_gaussian` — **the nondegenerate inhabitation**: a moment family, a class term
  whose `f0hat` is the Gaussian, and `f0 0 0 != 0`.

## Mathematical role

### The degenerate half exists to be a warning

`equilibriumClass_zero` and `initialClass_zero` say that **both** classes the headline quantifies
over are satisfied by the all-zero datum. So a headline of the form "for every admissible
equilibrium and every admissible initial datum, …" proves nothing by itself: *the nondegeneracy
conjunct is the headline's obligation, not the class's.* That is the same finding
`run_acceleration.md` §7 records for `Nonlinear.MainData` (satisfied by the all-zero datum twice)
and for `Limit.ScatteringData` (`scatteringData_zero`), and §8.4 requires the check in the pass that
*designs* the abstraction — which is this one.

### The nondegenerate half, and its three genuinely new pieces

Four of the class's hypotheses are free from the landed
`Volterra.Resolvent.perturbative_hypotheses_nonvacuous` and its two component lemmas
(`measurable_witnessGaussian`, `norm_witnessGaussian_le`). The three that are new:

1. **The moment family.** `IsVelocityMomentFamily` is a *naming* identity
   `d^alpha_zeta a_0 = i^{|alpha|} a_alpha`, so the higher moments are not a choice. Writing the mode
   cutoff as a real scalar multiple makes `hf0vel` **one** application of
   `iteratedCoordDerivX_const_smul`, uniformly in `k` — no case split, and no `d^alpha 0 = 0` lemma
   is needed. What remains is `i^{|alpha|}(-i)^{|alpha|} = 1`.
2. **The derivative.** From Mathlib's `hasStrictFDerivAt_norm_sq` (which needs no differentiability
   of the norm itself, the norm being squared) through `Real.hasDerivAt_exp` and
   `Complex.ofRealCLM`. `gaussianGrad` is written as `ofRealCLM.comp (c . innerSL R zeta)` rather
   than `c . (ofRealCLM.comp (innerSL R zeta))`, so that both the derivative identity and the norm
   bound are equations between `ofRealCLM` of real expressions.
3. **The budget `hG0bd`.** With `r = ||zeta||`: `<zeta>^{s*} <= <zeta> <= 1 + r` (from
   `P.hsstar : s* <= 1` and `1 <= <zeta>`), the bracket is at most `e^{-r^2/2}(1 + r + r^2)`,
   `1 + r + r^2 <= 3 e^{2r}`, and `(lambda_1+2)r - r^2/2 <= (lambda_1+2)^2/2` because
   `(r - (lambda_1+2))^2 >= 0`. So the budget is the explicit `3 e^{lambda_1} e^{(lambda_1+2)^2/2}`
   and **no poly-times-exponential sup lemma is needed** — which is why this came in well under the
   80–200 lines the P19 blueprint priced for it.

## Interval and regime

No time variable and no `eps` anywhere. `equilibriumClass_gaussian` holds in **every** dimension
`d`, including `d = 0` — unlike `perturbative_hypotheses_nonvacuous`, whose kernel-nondegeneracy
conjunct needs `0 < d` to have a nonzero mode. The nondegeneracy asserted here is of the
*equilibrium*, `f^0 != 0`, visible at `eta = 0` in every dimension; the P19 blueprint's sketch
carried an `hd : 0 < d` hypothesis which turns out to be unnecessary, so the landed statement is
strictly stronger than planned.

## Compatibility notes

⚠ **Disclosure.** `equilibriumClass_gaussian` is a witness for the **hypothesis set**, not a
physical Maxwellian. Nothing here claims `e^{-||eta||^2/2}` is the velocity Fourier transform of a
Vlasov equilibrium in this repository's own sense, nor that `witnessPotential`'s `(1/4)|k|^{-2}` is
the Coulomb potential at this normalization. Register entry `MATH-P07-maxwellian` records that its
`(P0-analytic)` half was already discharged and its Gevrey/moment half was not; parts (1) and (3)
above **are** that half, so the entry is **restated, not closed** — what is still owed is the
physical identification with its normalization pinned against the source.

`equilibriumClass_zero` is a `noncomputable def`, not a theorem: `Limit.EquilibriumClass` carries
data (`f0hat`, `gradf0hat` and three constants), so it lives in `Type`, not `Prop`.
`initialClass_zero` is a theorem because `Limit.InitialClass` is all-Prop.

## Downstream users

Whichever packet states the headline: `equilibriumClass_gaussian` is what makes the admissibility
class non-vacuous, and `equilibriumClass_zero`/`initialClass_zero` are what make the nondegeneracy
conjunct mandatory. `Meta/AxiomsAudit.lean` prints `equilibriumClass_gaussian`'s axioms.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- The physical Maxwellian remains `MATH-P07-maxwellian`.
- No nondegenerate `InitialClass` witness beyond `initialClass_zero` is landed; the class's fields
  are all satisfied by any smooth compactly-supported-in-frequency datum, and nothing downstream
  needs one yet.

## R11 Part A -- the zero datum at every admissible radius (2026-09-11)

`initialClass_zero` is now the `lam' = lambda_1` case of `initialClassAt_zero`, which inhabits
`Limit.InitialClassAt P lam'` at every radius in the class's own admissible window
`lam P 0 <= lam' <= lambda_1`. The warning is unchanged and applies to both.
