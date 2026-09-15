---
module_path: LandauDamping/Book/PublicAssembly/Existence.lean
import_path: LandauDamping.Book.PublicAssembly.Existence
namespace: LandauDamping.Limit
dependency_layer: Kinetic
status: partial
source: cleanld
alignment:
  - label: thm:MV
    declaration: exists_publicVlasovSolution
    status: partial
    divergence: "Formalizes `thm:MV`'s EXISTENCE and INITIAL-DATUM clauses (`cleanLD.tex:129-134`)
      at the source's own binders, and nothing else -- uniqueness, the field display and the
      scattering display are not claimed here. Narrower than the source on five recorded counts.
      (i) The exponent range is the OPEN `1/3 < s < 1` where the source prints `s in (1/3,1]`
      (locked decision 11, register `MATH-R1-endpoint-s-one`). (ii) The moment order is
      `m > d + 4` where the source prints `m > d/2 + 1` (locked decision 13). (iii) The classical
      solution is produced at a SINGLE horizon `T` supplied with the licences, where the source
      asks for one whose restriction to `[0,T)` is classical for EVERY `T > 0`; and the equation
      holds on the OPEN interval `(0,T)`, inherited from
      `Limit.EpsilonLimitEquationSetup.vlasov_everywhere`. (iv) The datum-side admissible classes
      `Limit.MomentData` and `Limit.GevData` are carried as hypotheses, inhabited in this tree only
      at the all-zero datum; the equilibrium-side class is NOT carried, being constructed from the
      Schwartz `f0` by `Limit.publicEquilibriumClass`. (v) Three construction licences are carried
      as hypotheses at the returned scale family -- the epsilon-uniform `RegClassResidual`, the
      pairwise `Limit.RegEnergyInput` and interval integrability of `regProfileRhs`
      (`MATH-R8-epsilonlimitsetup-uniform-regclass`, `MATH-P15D-regclass-globaldata`) -- together
      with the two conjugate-reflection pins of `MATH-P08-Wreal`. Additionally, `f0` and `h_in`
      enter through their coefficient data, and the initial trace is stated as an identity between
      the normalised inverse transforms of those data rather than between physical functions given
      independently, because this repository has no analysis-direction Fourier inversion on
      `T^d x R^d` (register `MATH-R9-reconstruction-injectivity`)."
  - label: thm:MV
    declaration: classicalSolution_zero_of_regInit
    status: proved
    divergence: "The initial-trace clause `F(0,x,v) = f0(v) + h_in(x,v)` of `cleanLD.tex:133-134`,
      at the coefficient data's own physical representatives. Exact as an identity: both summands
      carry the same `(2 pi)^{d/2}`, so the reading is equality and not proportionality. What it
      does not claim is that an arbitrary smooth `h_in` on `T^d x R^d` has such a coefficient
      datum; that is the missing inversion direction, not this statement."
tags:
  - public-assembly
  - epsilon-limit
  - classical-solution
  - vlasov
  - landau-damping
  - disclosure
---

# R10 Stage 1a — the public existence clause of `thm:MV`

## Main theorems

All three names below are declared in the `LandauDamping.Limit` namespace.

- `publicLDParameters_s3Admissible` — `s3Admissible P (d+1)` holds at R1's public parameters in **every** dimension; the `d ≤ 7` of `Limit.s3Admissible_dPlusOne` is an artefact of a constant `σ`, and `publicSigma d = 4d + 20` was chosen to grow with `d` precisely to clear the structural floor `σ ≥ 3d + 2` unconditionally.
- `classicalSolution_zero_of_regInit` — **the initial trace.** Nothing in this repository previously evaluated `classicalSolution` or `classicalReconstruction` at `t = 0`; at `t = 0` the free-transport shear is the identity, so the reconstruction splits into the equilibrium's velocity profile and the datum's own inverse transform.
- `exists_publicVlasovSolution` — `thm:MV`'s existence clause at `thm:MV`'s own binders: from `d ≥ 1`, `s ∈ (1/3,1)`, `λ₀ > λ₁ > λ₂ > 0`, `M₀ > d/2+1`, `m > d+4`, a Coulomb/Newton potential and a Schwartz equilibrium below R3's threshold, a classical solution of the physical Vlasov equation on `(0,T) × 𝕋^d × ℝ^d` with initial datum `f⁰ + h_in`.

## Mathematical role

The first of R10's two stages. Composes R1's parameter compiler
(`Limit.publicLDParameters`), R3's equilibrium bridge (`Limit.publicEquilibriumClass`) and R8's
classical reconstruction (`Limit.EpsilonLimitEquationSetup.classicalSolution`,
`vlasov_everywhere`) through `Limit.exists_epsilonLimitEquationSetup_of_classes`, so that the six
implementation-only quantities `s_∗, b, σ, λ_∞, a, δ` occur only inside the pinning hypothesis
`hP` and none of them is a binder.

### What is new here rather than re-pointed

Two things. `Limit.publicLDParameters_s3Admissible` removes a dimensional restriction that a
reader of `s3Admissible_dPlusOne` would have believed applied to the public theorem, and
`Limit.classicalSolution_zero_of_regInit` is the first statement in the tree about the
reconstruction at `t = 0` — the datum pinning previously existed only at the regularized scales,
and reaching the limit needs `Limit.EpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit`.

## Downstream users

`LandauDamping/Book/PublicAssembly.lean`, `LandauDamping/Book/IndependentComparator.lean`.

## Compatibility notes

The three construction licences are asked **at the returned scale family**, inside the existential,
which is the discipline `Limit.exists_epsilonLimitEquationSetup_of_classes` uses and the reason a
convenient family cannot be chosen to satisfy them.

## Deferred tasks

- **"For every `T > 0`" is not delivered.** The theorem produces a classical solution at one
  horizon. `Limit.GlobalEpsilonLimitSetup` packages a coherent horizon family and is the intended
  route; composing it with this theorem needs the licences at every horizon at once, which is not
  attempted here. Register entry `MATH-R10-single-horizon`.
- **The datum-side classes are not bridged from a physical `h_in`.** `Limit.publicEquilibriumClass`
  does this for the equilibrium; there is no counterpart for the perturbation, and
  `Limit.InitialClass`/`MomentData`/`GevData` are inhabited here only at the all-zero datum. This
  is the reason `f_in` enters as a coefficient family. Register entry
  `MATH-R10-datum-physical-bridge`.
