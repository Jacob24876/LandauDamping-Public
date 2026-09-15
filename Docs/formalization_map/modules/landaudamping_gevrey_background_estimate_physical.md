---
module_path: LandauDamping/Gevrey/Background/Estimate/Physical.lean
import_path: LandauDamping.Gevrey.Background.Estimate.Physical
namespace: LandauDamping.Background
dependency_layer: Asymptotics
status: production
source: p07-energy-linear-background
alignment:
  - label: eq:P07-plancherel
    declaration: tsum_lintegral_enorm_sq_srcCoeff_eq_boxNormSq
    status: proved
    divergence: the diagonal case of the isometry, on the measure-theoretic layer; the constant is
      exactly one, as `lem:P07-isometry` claims, and the polarized off-diagonal identity is not
      restated here -- see the "Deferred tasks" section.
  - label: eq:P07-plancherel
    declaration: twoPi_pow_mul_norm_inner_self_eq_tsum_integral
    status: proved
    divergence: the diagonal case again, in real-valued form, and it is the certificate that the
      factor appearing in the main statement is the source's own torus normalization rather than a
      convention artefact; constant exactly one.
  - label: def:P07-mult-domain
    declaration: boxNorm_eq_sqrt_weightedCoeffSq_of_srcRealizes
    status: proved
    divergence: the norm identity of the definition's last sentence, specialized to the mixed
      Sobolev-Gevrey weight, and needing no measurability or integrability hypothesis.
  - label: prop:P07-bg-verbatim
    declaration: abs_inner_background_le_physical
    status: proved
    divergence: the bound is stated in the **box** normalization the source itself fixes -- its
      `def:P07-fourier` puts the factor on the coefficient and its `lem:P07-isometry` proof uses the
      unnormalized torus measure -- so the pairing carries the torus volume factor and the solution
      factor is the box norm. The blueprint's display mixed the two normalizations and was therefore
      lossy; the form proved here is equivalent to the coefficient-side bound and hence strictly
      stronger than that display.
  - label: prop:P07-bg-quantified
    declaration: abs_inner_background_le_physical
    status: proved
    divergence: the fully quantified statement transported to the physical mixed space, with the
      constant of `eq:P07-Cstar` verbatim; same box-normalization note as the previous row.
tags:
  - landau-damping
  - gevrey
  - plancherel
  - physical-space
  - source-normalized
  - explicit-constant
  - asymptotics
---

# P07 slice 5, physical form -- `prop:P07-bg-verbatim` on the mixed space

The same bound as `Estimate/Pairing.lean`, with the pairing written as an inner product of honest
square-integrable functions on the mixed carrier rather than as a coefficient-side surrogate. This
is the blueprint's gate **G4-a**, and it is the constant-correctness decision of the whole layer.

## Main theorems

- `tsum_lintegral_enorm_sq_srcCoeff_eq_boxNormSq` -- `eq:P07-plancherel`, diagonal, on the measure-theoretic layer. **Constant exactly one.**
- `twoPi_pow_mul_norm_inner_self_eq_tsum_integral` -- `eq:P07-plancherel`, diagonal, real-valued. The certificate for the torus volume factor in the main statement.
- `boxNorm_eq_sqrt_weightedCoeffSq_of_srcRealizes` -- the norm identity of `def:P07-mult-domain` for the Gevrey weight, with no measurability or integrability hypothesis.
- `abs_inner_background_le_physical` -- **`prop:P07-bg-verbatim`** and **`prop:P07-bg-quantified`** on the mixed space.

## Mathematical role

Without this module the layer's conclusions are a coefficient-side surrogate rather than a
statement about square-integrable functions on the mixed carrier. With it, `prop:P07-bg-verbatim` is
formalized as written.

## Compatibility notes

**Gate G4-a, and why it is not cosmetic.** The source's velocity kernel has no factor of two pi;
Mathlib's has one, and the two are **not** related by a scalar -- they differ by a *dilation* of the
velocity frequency. Pointwise the dilation is free; against the torus normalization it cancels
exactly in equal dimensions, which is `plancherel_sourceNormalized_of_dim_eq` with constant one;
**but under a weight it moves the weight's argument**, and for a Gevrey weight the two arguments are
not comparable. Routing this statement through the base's general realization layer instead would
therefore have silently rescaled the Gevrey **radius**. It is routed through the source-normalized
realization predicate and the constant-one Plancherel identity, and neither the general realization
predicate nor its norm lemma appears anywhere in the module.

**Which normalization the statement is in.** `def:P07-fourier` puts the torus factor on the
*coefficient*, and `lem:P07-isometry`'s own proof integrates against the **unnormalized** torus
measure. So the source's mixed norm is the base's *box* norm, and the source's inner product is the
torus volume times the base's. The constant-one Plancherel identity is against the box norm, not
against the plain one. The statement is therefore phrased with the torus volume factor on the
pairing and the box norm on the solution factor -- which is *equivalent* to the coefficient-side
bound. The blueprint's literal display mixed the two normalizations and was lossy by a square root
of the torus volume; this is a disclosed strengthening, not a weakening.

**Cauchy-Schwarz is applied in the mixed space**, not transported from the coefficient side, because
transporting would need the *polarized* source-normalized Plancherel identity, which the base does
not have. Both routes give the same constant, the transform being unitary.

The three hypotheses `Estimate/Pairing.lean` needs for measurability and membership are dropped:
the realization predicate presupposes square-integrable objects, so `ass:P07-R`'s membership is
carried by the objects themselves. The solution and its realization hypothesis are carried **only
for source fidelity** -- Cauchy-Schwarz sees only the norm -- with a local linter suppression and the
reason stated in the docstring.

No `RegularizedVP` or `Carrier` name is in the import closure, so `MATH-torus-instance`'s diamond is
not crossed.

## Deferred tasks

- **`PROM-P07-polarized`**: the polarized source-normalized Plancherel identity is missing from
  `AnalysisBase` (only the diagonal forms exist), and it is general-purpose. It is *not* buried here.
  The off-diagonal identification of the source's inner product with the box-measure integral is
  stated in the module docstring and **certified only on the diagonal**.
- The physical twins of `cor:P07-P09` and `rem:P07-realpart` are not stated; if wanted they must use
  the same box normalization as this module rather than the coefficient-side spelling.
- No `sorry`/`admit`/`axiom`.
