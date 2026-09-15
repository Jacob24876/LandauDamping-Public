---
module_path: LandauDamping/Gevrey/Nonlinear/Cancellation/Realness.lean
import_path: LandauDamping.Gevrey.Nonlinear.Cancellation.Realness
namespace: LandauDamping.Nonlinear
dependency_layer: Asymptotics
status: partial
source: p08-energy-nonlinear-commutator
alignment:
  - label: lem:P08-real
    declaration: conjSymmetric_Seps
    status: partial
    divergence: clause (iii) for the regularizer factor only, and stated on the coefficient side.
      Conjugate symmetry of the input coefficient field is a hypothesis rather than a consequence of
      a.e.-realness of the underlying function, because the source's opening equivalence (a.e.-real
      iff conjugate-symmetric transform) is not formalized - register entry
      `MATH-P08-conjsym-open`.
  - label: lem:P08-real
    declaration: conjSymmetric_sobolevGevreyWeight_smul
    status: partial
    divergence: clause (iii) for the multiplier `B(t,.)` only. Same coefficient-side phrasing as the
      `conjSymmetric_Seps` row, and the multiplier is spelled with the bare-parameter
      `sobolevGevreyWeight sigma lam s` rather than `Gevrey.symbolB`, which is stated over
      `LDParameters` and so cannot enter this packet (`rem:P08-unused`).
  - label: lem:P08-real
    declaration: realValued_velocityMul
    status: partial
    divergence: clause (iii) for the `v^gamma` factor only, and stated in physical space rather than
      on the coefficient side. Multiplication by `v^gamma` is not a Fourier multiplier - on the
      coefficient side it is the differential operator obtained by differentiating in the velocity
      frequency - so there is no `ConjSymmetric`-shaped restatement; transporting this clause to the
      coefficient side is exactly the missing equivalence.
  - label: lem:P08-real
    declaration: densityTrace_conjSymmetric
    status: partial
    divergence: clause (i), with conjugate symmetry of the profile coefficient field as an explicit
      hypothesis in place of the source's assumption (R)(a) that `f_eps` is real, because the
      equivalence between the two is not formalized.
  - label: lem:P08-real
    declaration: fieldCoeff_conjSymmetric
    status: partial
    divergence: clause (ii)'s coefficient identity only. Realness and evenness of the kernel symbol
      are explicit hypotheses (`hWre`, `hWev`) rather than being read off the repository's standing
      decay hypothesis on `W`, which carries neither; and the concluding sentence of clause (ii) -
      that `E_eps(t,.)` and hence the transported field are real *functions* - is not derived.
      **CORRECTED 2026-08-06 (Audit 3, finding B1): it is not derived, but NOT for the reason this
      row gave.** The row said the step "is Fourier synthesis through the same missing equivalence",
      i.e. blocked on item 52. It is not blocked at all. `Background.fieldOfCoeff` is *defined* as
      the synthesis series `sum' l, mFourier l x . Eh l` (`Gevrey/Background/Field.lean:233`), and
      `field eps W a t x j` likewise; realness follows by reindexing that `tsum` under `l |-> -l`
      with Mathlib's `mFourier_neg : mFourier (-n) x = conj (mFourier n x)` -- roughly fifteen
      lines, using no `Lp.fourierTransform` conjugation law and no item 52. Item 52 is genuinely
      needed for the *other* half, realness of `B v^gamma S_eps f_eps` on the cylinder, where the
      object really is an `L^2` class rather than an explicit series. The distinction is
      load-bearing for R4: instantiating `drift_pairing_eq_zero_of_real` at the packet's field needs
      exactly this step, and a record saying it is blocked on a Mathlib gap would send R4 reaching
      for a `weaker:` hypothesis it does not need.
  - label: lem:P08-real
    status: not-formalized
    divergence: the elementary characterization the source's proof opens with - `h` in `L^1 + L^2`
      is real-valued a.e. if and only if its mixed transform satisfies conjugate symmetry - is
      blueprint item 52 and is absent. It needs an `L^2`-level conjugation law for the
      Fourier-Plancherel transform, which exists in neither Mathlib nor `AnalysisBase`. Register
      entry `MATH-P08-conjsym-open`.
  - label: ass:P08-W
    declaration: fieldCoeff_conjSymmetric
    status: partial
    divergence: only the realness and evenness clauses of the interaction-potential assumption are
      used, and they are carried as hypotheses on the single declaration that consumes them rather
      than being added to the repository's standing hypothesis bundle for `W`. The decay clause
      plays no role here.
tags:
  - landau-damping
  - gevrey
  - conjugate-symmetry
  - realness
  - fourier-multiplier
  - field-coefficient
  - asymptotics
---

# P08 slice 6, items 51 and 53-55 -- conjugate symmetry and how the regularizer, the Gevrey
multiplier and the Poisson solve preserve it

`lem:P08-real` of the P08 packet. Three clauses, one computation: a Fourier multiplier whose symbol
is **real** and **even** under negation of the joint frequency preserves the symmetry
`ĥ(-k,-η) = conj (ĥ(k,η))`.

## Main definitions

- `ConjSymmetric` -- the conjugate symmetry of a mixed coefficient field, `a(-k,-η) = conj (a(k,η))`. This is the right-hand side of the source's elementary characterization; only the symmetry is defined, not its equivalence with a.e.-realness.

## Main theorems

- `conjSymmetric_def` -- the definitional unfolding, for callers that prefer not to unfold a `def`.
- `ConjSymmetric.mul_real_even` -- **the engine**: multiplication by a real, even symbol preserves conjugate symmetry. Every clause of `lem:P08-real` is an instance of it.
- `sepsSymbol_neg` -- the Gaussian regularizer symbol is even.
- `sobolevGevreyWeight_neg` -- the Sobolev-Gevrey weight is even.
- `conjSymmetric_Seps` -- clause (iii) for the regularizer: `S_eps` preserves conjugate symmetry.
- `conjSymmetric_sobolevGevreyWeight_smul` -- clause (iii) for the Gevrey multiplier.
- `realValued_velocityMul` -- clause (iii) for the velocity weight, in physical space: multiplication by a real-valued function preserves a.e.-realness.
- `thetaepsFourier_neg` -- the velocity Gaussian's frequency transform is even.
- `conjSymmetric_Jeps` -- convolution in the velocity frequency with a real even kernel preserves conjugate symmetry. This is the step that `ConjSymmetric.mul_real_even` does **not** cover, the composite regularizer being a multiplier composed with a convolution rather than a multiplier.
- `densityTrace_conjSymmetric` -- clause (i): the regularized density trace inherits the symmetry, read at the on-line frequency.
- `fieldCoeff_conjSymmetric` -- clause (ii): with the kernel symbol real and even, the field coefficient inherits the symmetry componentwise.

## Mathematical role

The exact cancellation of the top-order transport term (`Cancellation.lean`) needs the transported
field to be a **real** vector field. This module is the propagation half of that: it shows that
every operator between the profile and the field preserves conjugate symmetry, which is the
coefficient-side avatar of realness.

The one step that is not a multiplier is the composite regularizer, whose velocity-Gaussian factor
acts as convolution in the velocity frequency. `conjSymmetric_Jeps` handles it with a change of
variables in the frequency integral; the change of variables is measure preserving, so no
integrability hypothesis is needed and the statement holds even where the Bochner integral is junk.

## Downstream users

`LandauDamping/Gevrey/Nonlinear/Cancellation.lean` (the realness input to `lem:P08-drift`(ii)), and,
when they land, the decomposition and assembly slices of P08.

## Compatibility notes

- Evenness of both symbols factors through `CylinderFourier.mixedBracket`, whose evenness is
  `Nonlinear/Regions.lean`'s `mixedBracket_neg` -- added by this packet because `AnalysisBase` has
  no such lemma. Promotion candidate, group (c) of `PROM-P08-base`.
- The negation change of variables in `conjSymmetric_Jeps` needs
  `(volume).IsNegInvariant` on Euclidean velocity-frequency space, which **does not synthesize**:
  it is supplied by term from `Measure.IsAddHaarMeasure.isNegInvariant_of_regular`.
- `integral_conj` does not fire under `rw` at `ℂ` (the `RCLike` star-ring instance is not
  syntactically the complex one), so it is applied with the expected type supplied. Same class as
  the general-normed-space `rw` hazard recorded in `AGENTS.md`.

## Deferred tasks

- **Blueprint item 52 is not formalized** (`MATH-P08-conjsym-open`). The a.e.-real / conjugate
  symmetric equivalence is what gate G3-A selected; its cost here is that every statement above
  reads conjugate symmetry in and writes conjugate symmetry out, and the realness hypothesis of
  `lem:P08-drift`(ii) is carried in physical space instead of being derived from realness of the
  profile. No declaration assumes the missing equivalence.
- `ConjSymmetric` and `ConjSymmetric.mul_real_even` are not Landau-specific and belong in
  `AnalysisBase` alongside the mixed transform. Promotion candidate, tracked with `mixedBracket_neg`.
