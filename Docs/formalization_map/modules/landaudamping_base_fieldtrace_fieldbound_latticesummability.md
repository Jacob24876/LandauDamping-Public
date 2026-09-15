---
module_path: LandauDamping/Base/FieldTrace/FieldBound/LatticeSummability.lean
import_path: LandauDamping.Base.FieldTrace.FieldBound.LatticeSummability
namespace: FieldTrace
dependency_layer: HarmonicAnalysis
source: p00a-field-trace-infra
status: production
alignment:
  - label: lem:P00A-poly-gaussian-sum
    declaration: poly_gaussian_lattice_summable
    status: proved
    divergence: the packet quantifies a >= 0, b real and eps > 0 and leaves the
      Gaussian rate c implicit, it being the positive rate produced by the
      density-trace bound earlier in the packet; Lean binds it explicitly with
      0 < c, which is the only reading under which the statement is true. The
      magnitude is latticeNorm k rather than the source Lean's
      Real.sqrt (latticeFreqSq k) -- the same real number, with the square root
      removed by the Stage-4 re-typing. Finiteness of a sum of nonnegative reals
      is stated as Summable.
  - label: eq:P00A-poly-gaussian-sum
    declaration: poly_gaussian_lattice_summable
    status: proved
    divergence: the displayed sum of the lemma above; one label, one declaration,
      and the two rows differ only in which of the packet's two labels they cite.
      Same divergences apply.
tags:
  - field-trace
  - field-bound
  - lattice-sum
  - gaussian-decay
  - summability
  - d1-quarantine
  - landau-damping
---

# Polynomial-Gaussian summability over the punctured lattice

P00A's `L4`/`M004`. Four declarations, arriving with Phase 4 Stage 5 slice 7, and **the one
analytic fact the entire field-bound chain rests on**:

    sum over 0 != k in Z^d of (1+|k|)^a |k|^b e^{-c eps^2 |k|^2}  <  infinity.

Everything in slices 7 and 8 -- the field series, its termwise derivatives, the `W^{N,inf}_x`
assembly -- converges because of this lemma and nothing else.

## Main theorems

- `summable_exp_neg_mul_sq_int` -- the one-dimensional Gaussian is summable over `Z`. Split the
  lattice with `summable_int_iff_summable_nat_and_neg`; each half is the natural-number Gaussian,
  dominated by the geometric series through `n <= n^2`.
- `summable_exp_neg_mul_sumSq` -- the Gaussian `e^{-c' sum_j k_j^2}` is summable over `Z^d`.
  Induction on `d`: the exponent is a **sum**, hence the summand a **product**, so the statement
  factors across `(Fin (d+1) -> Z) ~ Z x (Fin d -> Z)`.
- `summable_exp_neg_mul_latticeNormSq` -- the same with the exponent written `latticeNorm k ^ 2`.
- `poly_gaussian_lattice_summable` -- **`lem:P00A-poly-gaussian-sum` /
  `eq:P00A-poly-gaussian-sum`.** Comparison with the **half-strength** Gaussian: the polynomial
  collapse `(1+r)^a r^b <= (1+r)^A` with `A = a + |b|`, then `(1+r)^A <= e^{Ar}`, then the completed
  square `Ar <= A^2/(2c eps^2) + (c eps^2/2) r^2`.

## Excluding `k = 0` is load-bearing, and that is all it does

`|k|^b` is singular at the origin for negative `b`, and negative `b` is exactly the case the field
bound needs (`b = |beta| - gamma_W`, with `gamma_W` the kernel-decay exponent). Off the origin
`|k| >= 1`, which is what makes the polynomial collapse valid. The exclusion plays no other role,
and `M010.d` puts the origin back by hand because a single point is a finite set.

## Coverage: absent from both Mathlib and `AnalysisBase`, checked twice

Per the standing rule, the check was run on the deliverable **and** on its ingredients.

- **Mathlib has no bare `Summable (fun n : Z => Real.exp (-c * n^2))`.** It has the
  Poisson-summation *identity* `Real.tsum_exp_neg_mul_int_sq` and the Hurwitz/Jacobi-theta bounds,
  neither of which yields the summability statement on its own, and `ZLattice.summable_norm_rpow`
  is polynomial rather than Gaussian.
- **`AnalysisBase` has the polynomial lattice sum, not the Gaussian one.**
  `CylinderFourier.summable_latticeBracket_rpow_neg` is `sum_k <k>^{-2q} < infinity` for
  `d/2 < q`, and its bare-norm companion `summable_latticeNorm_rpow` is `private` there.

## An alternative route, rejected on purpose

One **can** prove `L4` from the base's `p`-series instead: dominate the Gaussian summand by
`<k>^{-(d+1)}` and cite `summable_latticeBracket_rpow_neg`. That would delete the two Gaussian
lemmas above. It was rejected because it costs about as much comparison work, it needs either the
`private` bare-norm version or an extra bracket-to-norm step, and it would **throw away the two
lemmas in this file that have no Landau-damping content at all** -- which are this file's entire
promotion value. Recorded so the choice is not silently revisited.

## Deviations from the source

- **The two Gaussian lemmas are not `private`.** The source keeps them private. They are the
  promotion candidates here, and a `private` in a dependency has already cost this project one
  verbatim duplicate (promotion-ledger entry `E3`); repeating that locally would be perverse.
- **`sqrt(latticeFreqSq k)` is `latticeNorm k`.** Third occurrence of the Stage-4 re-typing in this
  block. The source needed `have hrsq : r ^ 2 = latticeFreqSq k` to move between the magnitude and
  its square; here `latticeNorm k ^ 2` *is* the exponent, so the step disappears.
- **The Gaussian exponent is spelled `-(c * eps ^ 2) * latticeNorm k ^ 2`**, matching
  `densityTrace_bound` and `coeffMajorant`. The source alternates between this and
  `-(c * eps ^ 2 * r ^ 2)` and pays a shape-conversion `have` in every consumer for it. Same real
  number, `ring`-equal.

## Downstream users

`ModeBounds` (`M010.d`), where it is applied at `a = 0`, `b = m - gamma_W` for every derivative
order `m`. That is the file's only consumer, and through it the whole of slice 8.

## Compatibility notes

- **Written to the promotion standard.** Imports `Mathlib` plus `AnalysisBase.Geometry.PeriodicBox`
  and `AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket`, and nothing else.
- `positivity` cannot see that `latticeNorm` is a norm, so the nonnegativity of the summand is
  supplied by hand from `latticeNorm_nonneg`. Worth knowing before writing `positivity` anywhere
  near a `latticeNorm` `rpow`.
- **Verbatim port** of `PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 1-186 at TestProject
  tag `phase4-reference` (`d806e17`), modulo the deviations above.

## Deferred tasks

- No `sorry`/`admit`/`axiom`.
- **`summable_exp_neg_mul_sq_int` and `summable_exp_neg_mul_sumSq` are promotion candidates** with
  no domain content of any kind, and demonstrably absent upstream. Added to the promotion ledger.
